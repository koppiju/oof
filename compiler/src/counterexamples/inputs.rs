//! The inputs a function is run with: which functions can run, the values of each parameter that are likely to break
//! a condition, and how an input is written.

use crate::datastructures::ir::mir::{Body, Const, Operand, StatementKind, TerminatorKind};
use crate::datastructures::types::conditions::{CondExpr, Term, TermBase, TermStep, literal};
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::sigs::Typed;
use crate::datastructures::types::ty::{FloatTy, TyId, TyKind, Types};
use crate::interpreter::Argument;
use crate::passes::hbc::conditions::special_values;
use crate::testing::domain::{Sampler, interval};

/// The longest slice an input has (a constant of the function can ask for a longer one than the usual few elements).
const MAX_LEN: i128 = 64;

/// The integers near which the values of an integer parameter are tried besides the constants of the function.
const SMALL: [i128; 5] = [0, 1, -1, 2, 3];

/// Whether a run of `f` could show inputs for its conditions: it is pure, so that a run changes nothing and depends on
/// its inputs alone, and all its parameters have a [`Domain`].
pub(super) fn may_run(typed: &Typed, f: DefId) -> bool {
    let Some(sig) = typed.fns.get(&f) else { return false };
    typed.pure_fns.contains(&f) && sig.params.iter().all(|p| Domain::of(typed, &[], TermBase::Var, p.ty).is_some())
}

/// The values of a parameter.
#[derive(Debug, Clone)]
pub(super) enum Domain {
    /// an integer, `u1` or `char` within these bounds
    Whole { lo: i128, hi: i128 },
    /// a float of this width, whose values are its bits
    Float { width: u32 },
    /// a shared slice of such values
    Slice(Box<Domain>),
}

impl Domain {
    /// The domain of the parameter `base` of type `ty` under the preconditions `conds`, as far as they compare it with
    /// constants; `None` for a type whose values cannot be passed.
    pub fn of(typed: &Typed, conds: &[&CondExpr], base: TermBase, ty: TyId) -> Option<Domain> {
        let whole = |range| {
            let (lo, hi) = interval(conds, base, range);
            Domain::Whole { lo, hi }
        };
        Some(match typed.types.kind(ty) {
            TyKind::Int(int) => whole(int.range()),
            TyKind::Bool => whole((0, 1)),
            TyKind::Char => whole((0, 255)),
            TyKind::Float(f) => Domain::Float { width: if *f == FloatTy::F32 { 32 } else { 64 } },
            TyKind::Slice { mutable: false, elem } => match Domain::of(typed, &[], TermBase::Var, *elem)? {
                Domain::Slice(_) => return None,
                elem => Domain::Slice(Box::new(elem)),
            },
            _ => return None,
        })
    }

    /// The values to try, the simplest first; `constants`: those of the function and its conditions.
    pub fn telling(&self, constants: &[i128]) -> Vec<Argument> {
        let scalars = |values: Vec<i128>| values.into_iter().map(Argument::Scalar).collect();
        match self {
            Domain::Slice(elem) => {
                let elements = elem.scalars(constants);
                let few = &elements[..elements.len().min(4)];
                let mut out = vec![Vec::new()];
                out.extend(elements.iter().map(|e| vec![*e]));
                out.extend(few.iter().flat_map(|a| few.iter().map(|b| vec![*a, *b])));
                out.extend([few.to_vec(), few.iter().rev().copied().collect()]);
                let lengths = constants.iter().flat_map(|c| [*c, c.saturating_add(1)]).filter(|c| (2..=MAX_LEN).contains(c));
                out.extend(lengths.filter_map(|n| Some(vec![*few.first()?; n as usize])));
                out.into_iter().map(Argument::Slice).collect()
            }
            domain => scalars(domain.scalars(constants)),
        }
    }

    /// The telling values of a scalar.
    fn scalars(&self, constants: &[i128]) -> Vec<i128> {
        match self {
            Domain::Whole { lo, hi } if lo > hi => Vec::new(),
            Domain::Whole { lo, hi } => {
                let near = |c: &i128| [*c, c.saturating_sub(1), c.saturating_add(1)];
                let mut out: Vec<i128> =
                    SMALL.into_iter().chain([*lo, *hi]).chain(constants.iter().flat_map(near)).filter(|v| (lo..=hi).contains(&v)).collect();
                out.sort_by_key(|v| (v.unsigned_abs(), *v < 0));
                out.dedup();
                out
            }
            Domain::Float { width } => special_values(*width).unwrap_or_default(),
            Domain::Slice(_) => Vec::new(),
        }
    }

    /// A value drawn from the whole domain.
    pub fn sampled(&self, sampler: &mut Sampler) -> Argument {
        match self {
            Domain::Slice(elem) => {
                let len = sampler.within(0, 8);
                Argument::Slice((0..len).filter_map(|_| match elem.sampled(sampler) {
                    Argument::Scalar(v) => Some(v),
                    Argument::Slice(_) => None,
                }).collect())
            }
            Domain::Whole { lo, hi } => Argument::Scalar(sampler.within(*lo, *hi)),
            Domain::Float { width } => {
                let values = special_values(*width).unwrap_or_default();
                Argument::Scalar(values[sampler.within(0, values.len() as i128 - 1) as usize])
            }
        }
    }

    /// The simplest value of a scalar, towards which a counterexample shrinks (`None` for a float: its values are not
    /// ordered as their bits are).
    pub fn simplest(&self) -> Option<i128> {
        match self {
            Domain::Whole { lo, hi } => Some(0.clamp(*lo, *hi)),
            _ => None,
        }
    }
}

/// Whether the preconditions `conds` admit the input `case`; a condition that cannot be evaluated admits nothing.
pub(super) fn admits(types: &Types, conds: &[&CondExpr], case: &[Argument]) -> bool {
    let value = |b: &TermBase, path: &[TermStep]| match (case.get(b.arg()?)?, path) {
        (Argument::Scalar(v), []) => Some(*v),
        (Argument::Slice(elements), [.., TermStep::Len]) => Some(elements.len() as i128),
        _ => None,
    };
    conds.iter().all(|c| c.holds(types, &value) == Some(true))
}

/// The integer constants of the function with the body `body` and the preconditions `conds`, also of the conditions in
/// the body: where a condition changes its value is often near one of them.
pub(super) fn constants(body: &Body, conds: &[&CondExpr]) -> Vec<i128> {
    let mut out = Vec::new();
    conds.iter().for_each(|c| condition_constants(c, &mut out));
    let operand = |o: &Operand, out: &mut Vec<i128>| {
        if let Operand::Const(Const::Int { value, .. }) = o {
            // (a negative constant is the negation of a positive one)
            out.extend(i128::try_from(*value).into_iter().flat_map(|v| [v, -v]));
        }
    };
    for bb in &body.blocks {
        for st in &bb.statements {
            match &st.kind {
                StatementKind::Assign(_, rv) => rv.operands().iter().for_each(|o| operand(o, &mut out)),
                StatementKind::CondObligation(o) => condition_constants(&o.cond, &mut out),
                _ => {}
            }
        }
        match &bb.terminator.kind {
            TerminatorKind::Call { args, .. } => args.iter().for_each(|o| operand(o, &mut out)),
            TerminatorKind::Switch { targets, .. } => out.extend(targets.iter().filter_map(|(v, _)| i128::try_from(*v).ok())),
            _ => {}
        }
    }
    out.sort_unstable();
    out.dedup();
    out
}

fn condition_constants<B: Clone + PartialEq>(c: &CondExpr<B>, out: &mut Vec<i128>) {
    c.clone().visit_terms_mut(&mut |t| match t {
        Term::Int { value, .. } => out.push(*value),
        Term::Char(c) => out.push(i128::from(*c)),
        _ => {}
    });
}

/// The argument `a` for a parameter of type `ty` as the source writes it: `401`, `'a'`, `[1, 2]`.
pub(super) fn shown(types: &Types, ty: TyId, a: &Argument) -> String {
    match (a, types.kind(ty)) {
        (Argument::Slice(elements), TyKind::Slice { elem, .. }) => {
            let elements: Vec<String> = elements.iter().map(|v| literal(types, *elem, *v)).collect();
            format!("[{}]", elements.join(", "))
        }
        (Argument::Scalar(v), _) => literal(types, ty, *v),
        (Argument::Slice(_), _) => String::new(),
    }
}
