//! Conditions on parameters (preconditions, D86) and on variables (invariants, D148); book: `conditions.md`.
//!
//! A condition is a side-effect-free `u1` expression of a small fragment the compiler can reason about: comparisons
//! (`==`, `!=`, `<`, `<=`, `>`, `>=`) of *terms*, combined with `&&`, `||` and `!`. A term is a literal or the value
//! of a place: a parameter, the constrained variable or a global, followed by fields, dereferences of links and owners,
//! and at the end optionally `.len`, or the result of a call of a `@pure` function (D213) whose arguments are terms
//! or shared links to places ([`Term::Ref`]). Every compared term has a primitive type (an integer, a float, `u1` or
//! `char`). In
//! preconditions, integer terms can also be combined with `+`, `-`, `*`, `/` and `%` (Q101): such a precondition holds
//! only if its arithmetic is *defined* — every result fits into its type and no divisor is zero — and the comparison
//! holds, so the callee can compute the arithmetic without checks.
//!
//! The type checker turns the written condition into a [`CondExpr`] (`type_checker::conditions`); MIR construction
//! instantiates it at every call (with the argument places) and after every write of a constrained variable, and
//! hybrid borrow checking proves it there (`hbc::conditions`). Inside the function (and wherever the variable is
//! read) the condition is a fact.

mod eval;
mod parts;
mod values;

use std::hash::{Hash, Hasher};

use super::def::{DefId, ModuleId};
use super::ty::TyId;
use crate::datastructures::ir::ast::BinOp;
use crate::datastructures::span::Span;

pub use self::eval::Values;
pub use self::parts::PartStep;
pub use self::values::{PlaceValues, literal};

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
    /// The comparison operator of the binary operator `op`, if it is one.
    pub fn of(op: BinOp) -> Option<CmpOp> {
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

    /// The operator as written in the source.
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

/// An integer operator of a precondition's arithmetic.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum ArithOp {
    Add,
    Sub,
    Mul,
    Div,
    Rem,
}

impl ArithOp {
    /// The arithmetic operator of the binary operator `op`, if it is one (the checked `+ - * / %`).
    pub fn of(op: BinOp) -> Option<ArithOp> {
        Some(match op {
            BinOp::Add => ArithOp::Add,
            BinOp::Sub => ArithOp::Sub,
            BinOp::Mul => ArithOp::Mul,
            BinOp::Div => ArithOp::Div,
            BinOp::Rem => ArithOp::Rem,
            _ => return None,
        })
    }

    /// The binary operator of the arithmetic operator (the inverse of [`ArithOp::of`]).
    pub fn binop(self) -> BinOp {
        match self {
            ArithOp::Add => BinOp::Add,
            ArithOp::Sub => BinOp::Sub,
            ArithOp::Mul => BinOp::Mul,
            ArithOp::Div => BinOp::Div,
            ArithOp::Rem => BinOp::Rem,
        }
    }

    /// Whether `a op b` is `b op a`.
    pub fn commutative(self) -> bool {
        matches!(self, ArithOp::Add | ArithOp::Mul)
    }

    /// The exact result of `a op b` (division truncates toward zero, as at run time), if there is one: `None` for a
    /// division by zero or a result outside of `i128`. Whether it fits into a type is the caller's question.
    pub fn apply(self, a: i128, b: i128) -> Option<i128> {
        match self {
            ArithOp::Add => a.checked_add(b),
            ArithOp::Sub => a.checked_sub(b),
            ArithOp::Mul => a.checked_mul(b),
            ArithOp::Div => a.checked_div(b),
            ArithOp::Rem => a.checked_rem(b),
        }
    }

    /// The binding strength of the operator when rendered (`*`, `/`, `%` bind more tightly than `+`, `-`).
    fn precedence(self) -> u8 {
        match self {
            ArithOp::Add | ArithOp::Sub => 1,
            ArithOp::Mul | ArithOp::Div | ArithOp::Rem => 2,
        }
    }
}

/// An operand of a comparison.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum Term<B = TermBase> {
    /// the value at a place (of the primitive type `ty`)
    Place { base: B, path: Vec<TermStep>, ty: TyId },
    /// `lhs op rhs` of two integer terms of the type `ty` (preconditions only)
    Arith { op: ArithOp, lhs: Box<Term<B>>, rhs: Box<Term<B>>, ty: TyId },
    Int { value: i128, ty: TyId },
    /// the bits of the value as an `f64`
    Float { bits: u64, ty: TyId },
    Bool(bool),
    Char(u8),
    /// the result (of type `ty`) of a call of the `@pure` function `func` (D213) with the arguments `args`. Before
    /// monomorphization `func` may be generic, instantiated with `type_args`; afterwards it is the concrete function
    /// and `type_args` is empty. `name` is only shown; `method`: written as a method call (`args[0]` is the receiver)
    Call { func: DefId, name: String, method: bool, type_args: Vec<TyId>, args: Vec<Term<B>>, ty: TyId },
    /// a shared link (of type `ty`) to a place: only an argument of a [`Term::Call`] (`&k`, a method's receiver)
    Ref { base: B, path: Vec<TermStep>, ty: TyId },
}

/// Where the place of a term starts.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum TermBase {
    /// a parameter, by its position among the arguments of a call (a method's receiver `this` is the first)
    Arg(u32),
    /// the constrained variable itself
    Var,
    /// the result of the function (in its postcondition, D214: written as the function's name)
    Result,
    /// a global variable
    Global(DefId),
}

impl TermBase {
    /// The position of the parameter among the arguments, for a parameter.
    pub fn arg(&self) -> Option<usize> {
        match self {
            TermBase::Arg(i) => Some(*i as usize),
            _ => None,
        }
    }

    /// Whether the place `path` from here is `this.len` of a method of a sequence type, whose receiver is a link to the
    /// sequence.
    pub fn is_receiver_len(&self, path: &[TermStep]) -> bool {
        *self == TermBase::Arg(0) && path == [TermStep::Deref, TermStep::Len]
    }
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

/// A measure as written (`decreases e`): an unsigned integer term that every iteration of a loop, or every recursive
/// call of a function, makes smaller. Its terms are those of conditions without calls and without reads through links
/// or of globals: it is evaluated at run time where the compiler cannot prove that it decreases.
#[derive(Debug, Clone, PartialEq)]
pub struct Measure {
    pub term: Term,
    pub span: Span,
    /// the source text (on one line)
    pub text: String,
}

/// A condition as written: what the compiler reasons about, and where and how it is written.
#[derive(Debug, Clone, PartialEq)]
pub struct Condition {
    pub expr: CondExpr,
    pub span: Span,
    /// the source text (on one line)
    pub text: String,
}

/// The condition of a variable (D148) with where it is declared, as a local carries it: the variable itself, or a link
/// that stands for it.
#[derive(Debug, Clone)]
pub struct VarCond {
    /// the name of the variable
    pub name: String,
    pub cond: Condition,
    /// the module that declares the variable
    pub module: ModuleId,
    /// how many links lead from the local to the variable: 0 for the variable itself, 1 for the binding of a `lock` of
    /// it or a parameter that captures it by link, 2 for a captured link to such a binding
    pub derefs: usize,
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

    /// Whether a term of the condition computes with `+`, `-`, `*`, `/` or `%`.
    pub fn has_arithmetic(&self) -> bool {
        let arith = |t: &Term<B>| matches!(t, Term::Arith { .. });
        match self {
            CondExpr::Lit(_) => false,
            CondExpr::Not(c) => c.has_arithmetic(),
            CondExpr::And(a, b) | CondExpr::Or(a, b) => a.has_arithmetic() || b.has_arithmetic(),
            CondExpr::Cmp(_, a, b) => arith(a) || arith(b),
            CondExpr::Test(t) => arith(t),
        }
    }

    /// The bases of the places the terms of the condition read, in order (with repetitions).
    pub fn bases(&self) -> Vec<&B> {
        match self {
            CondExpr::Lit(_) => Vec::new(),
            CondExpr::Not(c) => c.bases(),
            CondExpr::And(a, b) | CondExpr::Or(a, b) => {
                let mut v = a.bases();
                v.extend(b.bases());
                v
            }
            CondExpr::Cmp(_, a, b) => {
                let mut v = a.bases();
                v.extend(b.bases());
                v
            }
            CondExpr::Test(t) => t.bases(),
        }
    }

    /// Whether a term of the condition calls a function.
    pub fn has_calls(&self) -> bool {
        match self {
            CondExpr::Lit(_) => false,
            CondExpr::Not(c) => c.has_calls(),
            CondExpr::And(a, b) | CondExpr::Or(a, b) => a.has_calls() || b.has_calls(),
            CondExpr::Cmp(_, a, b) => a.has_calls() || b.has_calls(),
            CondExpr::Test(t) => t.has_calls(),
        }
    }

    /// The functions the terms of the condition call (also in the arguments of calls), in order.
    pub fn called_fns(&self) -> Vec<DefId> {
        match self {
            CondExpr::Lit(_) => Vec::new(),
            CondExpr::Not(c) => c.called_fns(),
            CondExpr::And(a, b) | CondExpr::Or(a, b) => [a.called_fns(), b.called_fns()].concat(),
            CondExpr::Cmp(_, a, b) => [a.called_fns(), b.called_fns()].concat(),
            CondExpr::Test(t) => t.called_fns(),
        }
    }

    /// Whether `f` holds for one of the comparands of the condition (the terms it compares or tests, not their parts).
    pub fn any_comparand(&self, f: &dyn Fn(&Term<B>) -> bool) -> bool {
        match self {
            CondExpr::Lit(_) => false,
            CondExpr::Not(c) => c.any_comparand(f),
            CondExpr::And(a, b) | CondExpr::Or(a, b) => a.any_comparand(f) || b.any_comparand(f),
            CondExpr::Cmp(_, a, b) => f(a) || f(b),
            CondExpr::Test(t) => f(t),
        }
    }

    /// Calls `f` on every term of the condition, the parts of a term before the term.
    pub fn visit_terms_mut(&mut self, f: &mut dyn FnMut(&mut Term<B>)) {
        match self {
            CondExpr::Lit(_) => {}
            CondExpr::Not(c) => c.visit_terms_mut(f),
            CondExpr::And(a, b) | CondExpr::Or(a, b) => {
                a.visit_terms_mut(f);
                b.visit_terms_mut(f);
            }
            CondExpr::Cmp(_, a, b) => {
                a.visit_mut(f);
                b.visit_mut(f);
            }
            CondExpr::Test(t) => t.visit_mut(f),
        }
    }

    /// Replaces every type in the condition (those of its terms and the type arguments of its calls) by `f` of it.
    pub fn map_types(&mut self, f: &mut dyn FnMut(TyId) -> TyId) {
        self.visit_terms_mut(&mut |t| t.own_types_mut().into_iter().for_each(|ty| *ty = f(*ty)));
    }

    /// The condition with one and the same type in place of all of its types, and these types in their order: two
    /// conditions are the same if both parts are.
    pub fn split_types(&self) -> (Self, Vec<TyId>)
    where
        B: Clone,
    {
        let (mut shape, mut types) = (self.clone(), Vec::new());
        shape.map_types(&mut |t| {
            types.push(t);
            TyId(0)
        });
        (shape, types)
    }

    /// The condition with every term `Place { base, path, .. }` replaced by `f(base, path, ty)` (also the arguments
    /// of calls; a [`Term::Ref`] to a place becomes a link to the place `f` gives).
    pub fn map_terms<C>(&self, f: &mut TermMap<B, C>) -> CondExpr<C> {
        let term = |t: &Term<B>, f: &mut TermMap<B, C>| t.map_places(f);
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

impl CondExpr {
    /// The fields of the struct value ([`TermBase::Var`]) the condition reads, by index, in order and without
    /// duplicates: the first steps of its places (a field condition reads the fields of its struct, D240).
    pub fn fields_read(&self) -> Vec<u32> {
        let mut out = Vec::new();
        self.map_terms(&mut |base, path, ty| {
            if let (TermBase::Var, Some(TermStep::Field { index, .. })) = (base, path.first()) {
                out.push(*index);
            }
            Term::<()>::Place { base: (), path: Vec::new(), ty }
        });
        out.sort_unstable();
        out.dedup();
        out
    }
}

impl<B: Clone> Term<B> {
    /// The term with every `Place { base, path, .. }` in it replaced by `f(base, path, ty)`.
    pub fn map_places<C>(&self, f: &mut TermMap<B, C>) -> Term<C> {
        match self {
            Term::Place { base, path, ty } => f(base, path, *ty),
            Term::Arith { op, lhs, rhs, ty } => {
                let lhs = Box::new(lhs.map_places(f));
                Term::Arith { op: *op, lhs, rhs: Box::new(rhs.map_places(f)), ty: *ty }
            }
            Term::Ref { base, path, ty } => match f(base, path, *ty) {
                Term::Place { base, path, .. } => Term::Ref { base, path, ty: *ty },
                other => other,
            },
            Term::Call { func, name, method, type_args, args, ty } => Term::Call {
                func: *func,
                name: name.clone(),
                method: *method,
                type_args: type_args.clone(),
                args: args.iter().map(|a| a.map_places(f)).collect(),
                ty: *ty,
            },
            Term::Int { value, ty } => Term::Int { value: *value, ty: *ty },
            Term::Float { bits, ty } => Term::Float { bits: *bits, ty: *ty },
            Term::Bool(b) => Term::Bool(*b),
            Term::Char(c) => Term::Char(*c),
        }
    }

    /// The bases of the places the term reads (also through the arguments of calls), in order.
    pub fn bases(&self) -> Vec<&B> {
        match self {
            Term::Place { base, .. } | Term::Ref { base, .. } => vec![base],
            Term::Arith { lhs, rhs, .. } => {
                let mut v = lhs.bases();
                v.extend(rhs.bases());
                v
            }
            Term::Call { args, .. } => args.iter().flat_map(Term::bases).collect(),
            Term::Int { .. } | Term::Float { .. } | Term::Bool(_) | Term::Char(_) => Vec::new(),
        }
    }
}

impl<B> Term<B> {
    /// Whether the term calls a function (also in an argument or an operand).
    pub fn has_calls(&self) -> bool {
        match self {
            Term::Call { .. } => true,
            Term::Arith { lhs, rhs, .. } => lhs.has_calls() || rhs.has_calls(),
            _ => false,
        }
    }

    /// The functions the term calls (also in its arguments and operands), in order.
    pub fn called_fns(&self) -> Vec<DefId> {
        match self {
            Term::Call { func, args, .. } => std::iter::once(*func).chain(args.iter().flat_map(Term::called_fns)).collect(),
            Term::Arith { lhs, rhs, .. } => [lhs.called_fns(), rhs.called_fns()].concat(),
            _ => Vec::new(),
        }
    }

    /// The types that the term names itself (not those of its parts).
    pub fn own_types_mut(&mut self) -> Vec<&mut TyId> {
        match self {
            Term::Call { type_args, ty, .. } => type_args.iter_mut().chain([ty]).collect(),
            Term::Place { ty, .. }
            | Term::Ref { ty, .. }
            | Term::Arith { ty, .. }
            | Term::Int { ty, .. }
            | Term::Float { ty, .. } => vec![ty],
            Term::Bool(_) | Term::Char(_) => Vec::new(),
        }
    }

    /// Calls `f` on the parts of the term (operands, arguments), then on the term.
    pub fn visit_mut(&mut self, f: &mut dyn FnMut(&mut Term<B>)) {
        match self {
            Term::Call { args, .. } => args.iter_mut().for_each(|a| a.visit_mut(f)),
            Term::Arith { lhs, rhs, .. } => {
                lhs.visit_mut(f);
                rhs.visit_mut(f);
            }
            _ => {}
        }
        f(self);
    }

    /// The term in source syntax, with the bases named by `name`.
    pub fn render(&self, name: &dyn Fn(&B) -> String) -> String {
        self.render_prec(name, 0)
    }

    /// The term in source syntax, parenthesized if it is arithmetic binding less tightly than `prec`.
    fn render_prec(&self, name: &dyn Fn(&B) -> String, prec: u8) -> String {
        match self {
            Term::Arith { op, lhs, rhs, .. } => {
                let own = op.precedence();
                let symbol = op.binop().symbol();
                let s = format!("{} {symbol} {}", lhs.render_prec(name, own), rhs.render_prec(name, own + 1));
                if own < prec { format!("({s})") } else { s }
            }
            Term::Place { base, path, .. } => render_place(&name(base), path),
            Term::Ref { base, path, .. } => format!("&{}", render_place(&name(base), path)),
            // the receiver is passed as a link: `xs.contains(&k)`, not `(&xs).contains(&k)`
            Term::Call { name: f, method: true, args, .. } if let Some((recv, rest)) = args.split_first() => {
                let recv = match recv {
                    Term::Ref { base, path, .. } => render_place(&name(base), path),
                    r => r.render(name),
                };
                format!("{recv}.{f}({})", render_args(rest, name))
            }
            Term::Call { name: f, args, .. } => format!("{f}({})", render_args(args, name)),
            Term::Int { value, .. } => value.to_string(),
            Term::Float { bits, .. } => format!("{:?}", f64::from_bits(*bits)),
            Term::Bool(b) => b.to_string(),
            Term::Char(c) => format!("'{}'", (*c as char).escape_default()),
        }
    }
}

/// The place `base` followed by the steps of `path`, in source syntax.
fn render_place(base: &str, path: &[TermStep]) -> String {
    let mut s = base.to_string();
    for step in path {
        match step {
            TermStep::Field { name, .. } => s = format!("{s}.{name}"),
            TermStep::Deref => {}
            TermStep::Len => s += ".len",
        }
    }
    s
}

/// The arguments of a call, in source syntax.
fn render_args<B>(args: &[Term<B>], name: &dyn Fn(&B) -> String) -> String {
    args.iter().map(|a| a.render(name)).collect::<Vec<_>>().join(", ")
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
    fn arithmetic_renders_with_the_parentheses_it_needs() {
        let name = |b: &TermBase| match b {
            TermBase::Arg(i) => ["n", "m"][*i as usize].to_string(),
            _ => "x".into(),
        };
        let arith = |op, lhs, rhs| Term::Arith { op, lhs: Box::new(lhs), rhs: Box::new(rhs), ty: TyId(0) };
        let sum = arith(ArithOp::Add, arg(0), Term::Int { value: 1, ty: TyId(0) });
        let product = arith(ArithOp::Mul, sum.clone(), arg(1));
        assert_eq!(product.render(&name), "(n + 1) * m");
        let difference = arith(ArithOp::Sub, arg(0), arith(ArithOp::Sub, arg(1), arg(0)));
        assert_eq!(difference.render(&name), "n - (m - n)");
        let row = arith(ArithOp::Add, arith(ArithOp::Mul, arg(0), arg(1)), arg(1));
        assert_eq!(row.render(&name), "n * m + m");
        assert_eq!(product.bases(), vec![&TermBase::Arg(0), &TermBase::Arg(1)]);
    }

    #[test]
    fn arithmetic_is_exact_or_undefined() {
        assert_eq!(ArithOp::Div.apply(-7, 2), Some(-3));
        assert_eq!(ArithOp::Rem.apply(-7, 2), Some(-1));
        assert_eq!(ArithOp::Div.apply(1, 0), None);
        assert_eq!(ArithOp::Mul.apply(i128::MAX, 2), None);
    }

    #[test]
    fn calls_render_as_written() {
        let name = |b: &TermBase| match b {
            TermBase::Arg(i) => ["xs", "k"][*i as usize].to_string(),
            _ => "x".into(),
        };
        let link = |i| Term::Ref { base: TermBase::Arg(i), path: vec![], ty: TyId(0) };
        let call = |name: &str, method, args| Term::Call { func: DefId(0), name: name.into(), method, type_args: vec![], args, ty: TyId(0) };
        let contains = call("contains", true, vec![link(0), link(1)]);
        assert_eq!(contains.render(&name), "xs.contains(&k)");
        assert_eq!(call("is_sorted", false, vec![arg(0)]).render(&name), "is_sorted(xs)");
        let c = CondExpr::And(Box::new(CondExpr::Test(contains)), Box::new(CondExpr::Lit(true)));
        assert!(c.has_calls() && !CondExpr::<TermBase>::Lit(true).has_calls());
        assert_eq!(c.conjuncts()[0].render(&name), "xs.contains(&k)");
    }

    #[test]
    fn parameter_names_do_not_take_part_in_identity() {
        assert_eq!(ParamNames(vec![Some("a".into())]), ParamNames(vec![Some("b".into())]));
    }
}
