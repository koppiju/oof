//! Evaluating a condition on known values: the test runs of preconditions (`report::probe`) and the inputs of
//! parameterized tests (`testing`) decide with it which inputs run. Only a fragment evaluates: comparisons and
//! tests of whole values (no fields, no lengths, no calls) and of integer, `u1` and `char` literals, with the
//! arithmetic of preconditions. A value is an `i128`: an integer as it is, `u1` as 0 or 1, a `char` as its code.

use super::{CmpOp, CondExpr, Term, TermBase};

/// The value of a place of a condition: `None` if it is not known.
pub type Values<'a> = dyn Fn(&TermBase) -> Option<i128> + 'a;

impl CondExpr {
    /// Whether the condition can be evaluated with [`CondExpr::eval`] when the places with a base that `known`
    /// accepts have values: every place it reads is such a base itself (no field, no length, no call), every
    /// literal an integer, `u1` or `char`.
    pub fn evaluable(&self, known: &dyn Fn(&TermBase) -> bool) -> bool {
        match self {
            CondExpr::Lit(_) => true,
            CondExpr::Not(c) => c.evaluable(known),
            CondExpr::And(a, b) | CondExpr::Or(a, b) => a.evaluable(known) && b.evaluable(known),
            CondExpr::Cmp(_, a, b) => evaluable_term(a, known) && evaluable_term(b, known),
            CondExpr::Test(t) => evaluable_term(t, known),
        }
    }

    /// The value of an [`evaluable`](CondExpr::evaluable) condition for the values of its places; `None` if a
    /// value is unknown or its arithmetic fails (a division by zero, a result beyond 128 bits).
    pub fn eval(&self, values: &Values) -> Option<bool> {
        Some(match self {
            CondExpr::Lit(b) => *b,
            CondExpr::Not(c) => !c.eval(values)?,
            CondExpr::And(a, b) => a.eval(values)? && b.eval(values)?,
            CondExpr::Or(a, b) => a.eval(values)? || b.eval(values)?,
            CondExpr::Cmp(op, a, b) => compare(*op, value(a, values)?, value(b, values)?),
            CondExpr::Test(t) => value(t, values)? != 0,
        })
    }
}

fn evaluable_term(t: &Term, known: &dyn Fn(&TermBase) -> bool) -> bool {
    match t {
        Term::Place { base, path, .. } => path.is_empty() && known(base),
        Term::Int { .. } | Term::Bool(_) | Term::Char(_) => true,
        Term::Arith { lhs, rhs, .. } => evaluable_term(lhs, known) && evaluable_term(rhs, known),
        Term::Float { .. } | Term::Call { .. } | Term::Ref { .. } => false,
    }
}

/// The value of an evaluable term.
fn value(t: &Term, values: &Values) -> Option<i128> {
    match t {
        Term::Place { base, path, .. } if path.is_empty() => values(base),
        Term::Int { value, .. } => Some(*value),
        Term::Bool(b) => Some(i128::from(*b)),
        Term::Char(c) => Some(i128::from(*c)),
        Term::Arith { op, lhs, rhs, .. } => op.apply(value(lhs, values)?, value(rhs, values)?),
        _ => None,
    }
}

fn compare(op: CmpOp, a: i128, b: i128) -> bool {
    match op {
        CmpOp::Eq => a == b,
        CmpOp::Ne => a != b,
        CmpOp::Lt => a < b,
        CmpOp::Le => a <= b,
        CmpOp::Gt => a > b,
        CmpOp::Ge => a >= b,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::datastructures::types::conditions::ArithOp;
    use crate::datastructures::types::ty::TyId;

    fn arg(i: u32) -> Term {
        Term::Place { base: TermBase::Arg(i), path: vec![], ty: TyId(0) }
    }

    fn int(value: i128) -> Term {
        Term::Int { value, ty: TyId(0) }
    }

    fn args(v: &[i128]) -> impl Fn(&TermBase) -> Option<i128> + '_ {
        |b| v.get(b.arg()?).copied()
    }

    #[test]
    fn arithmetic_is_evaluated_without_overflow() {
        let sum = Term::Arith { op: ArithOp::Add, lhs: Box::new(arg(0)), rhs: Box::new(arg(1)), ty: TyId(0) };
        let cond = CondExpr::Cmp(CmpOp::Le, sum, int(3));
        assert!(cond.evaluable(&|b| b.arg().is_some()));
        assert_eq!(cond.eval(&args(&[1, 2])), Some(true));
        assert_eq!(cond.eval(&args(&[i128::MAX, 1])), None);
    }

    /// `u1` places are tested, `char` literals compare as their codes; a place with an unknown base is not evaluable.
    #[test]
    fn tests_and_char_literals_evaluate() {
        let flag = CondExpr::Test(arg(0));
        assert_eq!(flag.eval(&args(&[1])), Some(true));
        assert_eq!(flag.eval(&args(&[0])), Some(false));
        let var = Term::Place { base: TermBase::Var, path: vec![], ty: TyId(0) };
        let letter = CondExpr::Cmp(CmpOp::Ge, var, Term::Char(b'a'));
        assert!(letter.evaluable(&|b| *b == TermBase::Var));
        assert!(!letter.evaluable(&|b| b.arg().is_some()));
        assert_eq!(letter.eval(&|_| Some(i128::from(b'b'))), Some(true));
    }
}
