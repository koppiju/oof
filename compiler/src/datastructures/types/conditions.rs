//! Conditions on parameters (preconditions, D86) and on variables (invariants, D148); book: `conditions.md`.
//!
//! A condition is a side-effect-free `u1` expression of a small fragment the compiler can reason about: comparisons
//! (`==`, `!=`, `<`, `<=`, `>`, `>=`) of *terms*, combined with `&&`, `||` and `!`. A term is a literal or the value
//! of a place: a parameter, the constrained variable or a global, followed by fields, dereferences of links and owners,
//! and at the end optionally `.len`. Every term has a primitive type (an integer, a float, `u1` or `char`).
//!
//! The type checker turns the written condition into a [`CondExpr`] (`type_checker::conditions`); MIR construction
//! instantiates it at every call (with the argument places) and after every write of a constrained variable, and
//! hybrid borrow checking proves it there (`hbc::conditions`). Inside the function (and wherever the variable is
//! read) the condition is a fact.

use std::hash::{Hash, Hasher};

use super::def::DefId;
use super::ty::TyId;
use crate::datastructures::span::Span;

/// A condition as the compiler reasons about it. The places of its terms start at a `B`: a [`TermBase`] in
/// signatures and types, a MIR place once it is instantiated at a call or write.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum CondExpr<B = TermBase> {
    Lit(bool),
    Not(Box<CondExpr<B>>),
    And(Box<CondExpr<B>>, Box<CondExpr<B>>),
    Or(Box<CondExpr<B>>, Box<CondExpr<B>>),
    Cmp(CmpOp, Term<B>, Term<B>),
    /// a term of type `u1`
    Test(Term<B>),
}

/// A comparison operator of a condition.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum CmpOp {
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
}

impl CmpOp {
    pub fn symbol(self) -> &'static str {
        match self {
            CmpOp::Eq => "==",
            CmpOp::Ne => "!=",
            CmpOp::Lt => "<",
            CmpOp::Le => "<=",
            CmpOp::Gt => ">",
            CmpOp::Ge => ">=",
        }
    }
}

/// An operand of a comparison.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum Term<B = TermBase> {
    /// the value at a place (of the primitive type `ty`)
    Place { base: B, path: Vec<TermStep>, ty: TyId },
    Int { value: i128, ty: TyId },
    /// the bits of the value as an `f64`
    Float { bits: u64, ty: TyId },
    Bool(bool),
    Char(u8),
}

/// Where the place of a term starts.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum TermBase {
    /// a parameter, by its position among the arguments of a call (a method's receiver `this` is the first)
    Arg(u32),
    /// the constrained variable itself
    Var,
    /// a global variable
    Global(DefId),
}

/// A step from a place to a part of it.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum TermStep {
    /// the field with this index (the name is only shown)
    Field { index: u32, name: String },
    /// the target of a link or owner
    Deref,
    /// the length of the array, slice or growable array (always the last step)
    Len,
}

/// A condition as written: what the compiler reasons about, and where and how it is written.
#[derive(Debug, Clone, PartialEq)]
pub struct Condition {
    pub expr: CondExpr,
    pub span: Span,
    /// the source text (on one line)
    pub text: String,
}

/// The parameter names of a function type with conditions, only for showing the conditions: they do not take part in
/// the identity of the type (`fn u0 (u32 a: a > 0)` and `fn u0 (u32 b: b > 0)` are the same type).
#[derive(Debug, Clone, Default)]
pub struct ParamNames(pub Vec<Option<String>>);

impl PartialEq for ParamNames {
    fn eq(&self, _: &ParamNames) -> bool {
        true
    }
}

impl Eq for ParamNames {}

impl Hash for ParamNames {
    fn hash<H: Hasher>(&self, _: &mut H) {}
}

/// A replacement of the place terms of a condition (see [`CondExpr::map_terms`]).
pub type TermMap<'f, B, C> = dyn FnMut(&B, &[TermStep], TyId) -> Term<C> + 'f;

impl<B: Clone + PartialEq> CondExpr<B> {
    /// The conjuncts of the condition (`a && b` → `[a, b]`), in order.
    pub fn conjuncts(&self) -> Vec<&CondExpr<B>> {
        match self {
            CondExpr::And(a, b) => {
                let mut v = a.conjuncts();
                v.extend(b.conjuncts());
                v
            }
            c => vec![c],
        }
    }

    /// The condition with every term `Place { base, path, .. }` replaced by `f(base, path, ty)`.
    pub fn map_terms<C>(&self, f: &mut TermMap<B, C>) -> CondExpr<C> {
        let term = |t: &Term<B>, f: &mut TermMap<B, C>| match t {
            Term::Place { base, path, ty } => f(base, path, *ty),
            Term::Int { value, ty } => Term::Int { value: *value, ty: *ty },
            Term::Float { bits, ty } => Term::Float { bits: *bits, ty: *ty },
            Term::Bool(b) => Term::Bool(*b),
            Term::Char(c) => Term::Char(*c),
        };
        match self {
            CondExpr::Lit(b) => CondExpr::Lit(*b),
            CondExpr::Not(c) => CondExpr::Not(Box::new(c.map_terms(f))),
            CondExpr::And(a, b) => CondExpr::And(Box::new(a.map_terms(f)), Box::new(b.map_terms(f))),
            CondExpr::Or(a, b) => CondExpr::Or(Box::new(a.map_terms(f)), Box::new(b.map_terms(f))),
            CondExpr::Cmp(op, a, b) => {
                let a = term(a, f);
                CondExpr::Cmp(*op, a, term(b, f))
            }
            CondExpr::Test(t) => CondExpr::Test(term(t, f)),
        }
    }

    /// The condition in source syntax, with the bases named by `name`.
    pub fn render(&self, name: &dyn Fn(&B) -> String) -> String {
        self.render_prec(name, 0)
    }

    fn render_prec(&self, name: &dyn Fn(&B) -> String, prec: u8) -> String {
        let (s, own) = match self {
            CondExpr::Lit(b) => (b.to_string(), 3),
            CondExpr::Not(c) => (format!("!{}", c.render_prec(name, 3)), 3),
            CondExpr::And(a, b) => (format!("{} && {}", a.render_prec(name, 1), b.render_prec(name, 2)), 1),
            CondExpr::Or(a, b) => (format!("{} || {}", a.render_prec(name, 0), b.render_prec(name, 1)), 0),
            CondExpr::Cmp(op, a, b) => (format!("{} {} {}", a.render(name), op.symbol(), b.render(name)), 2),
            CondExpr::Test(t) => (t.render(name), 3),
        };
        if own < prec { format!("({s})") } else { s }
    }
}

impl<B> Term<B> {
    /// The term in source syntax, with the bases named by `name`.
    pub fn render(&self, name: &dyn Fn(&B) -> String) -> String {
        match self {
            Term::Place { base, path, .. } => {
                let mut s = name(base);
                for step in path {
                    match step {
                        TermStep::Field { name, .. } => s = format!("{s}.{name}"),
                        TermStep::Deref => {}
                        TermStep::Len => s += ".len",
                    }
                }
                s
            }
            Term::Int { value, .. } => value.to_string(),
            Term::Float { bits, .. } => format!("{:?}", f64::from_bits(*bits)),
            Term::Bool(b) => b.to_string(),
            Term::Char(c) => format!("'{}'", (*c as char).escape_default()),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn arg(i: u32) -> Term {
        Term::Place { base: TermBase::Arg(i), path: vec![], ty: TyId(0) }
    }

    #[test]
    fn rendering_parenthesizes_by_precedence() {
        let name = |b: &TermBase| match b {
            TermBase::Arg(i) => ["a", "b"][*i as usize].to_string(),
            _ => "x".into(),
        };
        let ne = CondExpr::Cmp(CmpOp::Ne, arg(1), Term::Int { value: 0, ty: TyId(0) });
        let lt = CondExpr::Cmp(CmpOp::Lt, arg(0), arg(1));
        let or = CondExpr::Or(Box::new(ne.clone()), Box::new(lt.clone()));
        let and = CondExpr::And(Box::new(or), Box::new(CondExpr::Not(Box::new(lt))));
        assert_eq!(and.render(&name), "(b != 0 || a < b) && !(a < b)");
        assert_eq!(and.conjuncts().len(), 2);
    }

    #[test]
    fn parameter_names_do_not_take_part_in_identity() {
        assert_eq!(ParamNames(vec![Some("a".into())]), ParamNames(vec![Some("b".into())]));
    }
}
