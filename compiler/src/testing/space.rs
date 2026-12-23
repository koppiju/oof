//! The input space of a parameterized test: its parameters and the globals it assigns `test::any()` to, each with
//! the interval of its values, and the conditions that restrict them (the preconditions of the parameters, the
//! conditions of the globals), which decide exactly which inputs run. A value is an `i128`: an integer as it is,
//! `u1` as 0 or 1, a `char` as its code, an enum value as its variant id (`VariantIds::code`), which the variants of
//! one enum take consecutively.

use super::case::value_arg;
use super::domain::{self, Inputs, Plan};
use crate::datastructures::types::conditions::{CondExpr, TermBase};
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::sigs::Typed;
use crate::datastructures::types::test_plans::TestMode;
use crate::datastructures::types::ty::{IntTy, TyId, TyKind};
use crate::passes::resolver::Program;

/// `@test(exhaustive)` runs at most this many inputs: beyond, enumerating them would take too long anyway.
pub(crate) const EXHAUSTIVE_MAX: u128 = 1 << 20;

/// How the values of an input are written.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum Kind {
    Int(IntTy),
    Bool,
    Char,
    /// a plain enum: the names of its variants, whose ids start at `first_id`
    Enum { variants: Vec<String>, first_id: i128 },
}

/// One input: a parameter or a global.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct Input {
    pub name: String,
    pub kind: Kind,
    /// the values its type and the comparisons of its condition with constants allow
    pub interval: (i128, i128),
}

/// The inputs of a test, the parameters first, and their conditions.
#[derive(Debug)]
pub(crate) struct Space<'t> {
    pub inputs: Vec<Input>,
    /// the preconditions of the parameters
    preconditions: Vec<&'t CondExpr>,
    /// the condition of each global input that has one, with the index of the input
    global_conds: Vec<(usize, &'t CondExpr)>,
    pub mode: TestMode,
}

impl<'t> Space<'t> {
    /// The input space of the test `test`, if it has inputs (a plan).
    pub fn of(program: &Program, typed: &'t Typed, test: DefId) -> Option<Space<'t>> {
        let plan = typed.test_plans.get(&test)?;
        let mut space = Space::of_params(typed, test, plan.mode)?;
        for g in &plan.globals {
            let (kind, range) = kind(typed, typed.statics.get(g)?.0)?;
            let cond = typed.static_conds.get(g).map(|c| &c.expr);
            let interval = domain::interval(&Vec::from_iter(cond), TermBase::Var, range);
            if let Some(cond) = cond {
                space.global_conds.push((space.inputs.len(), cond));
            }
            space.inputs.push(Input { name: program.def(*g).name.clone(), kind, interval });
        }
        Some(space)
    }

    /// The space of the parameters of the function `f` under its preconditions, with the cases of `mode`, if every
    /// parameter is an input (an integer, `bool`, `char` or plain enum); also for `oofc check-fn`.
    pub fn of_params(typed: &'t Typed, f: DefId, mode: TestMode) -> Option<Space<'t>> {
        let sig = typed.fns.get(&f)?;
        let preconditions: Vec<&CondExpr> = sig.params.iter().filter_map(|p| Some(&p.cond.as_ref()?.expr)).collect();
        let mut inputs = Vec::new();
        for (i, p) in sig.params.iter().enumerate() {
            let (kind, range) = kind(typed, p.ty)?;
            let interval = domain::interval(&preconditions, TermBase::Arg(i as u32), range);
            inputs.push(Input { name: p.name.clone(), kind, interval });
        }
        Some(Space { inputs, preconditions, global_conds: Vec::new(), mode })
    }

    /// The space of `inputs` without conditions, for tests of the code that uses spaces.
    #[cfg(test)]
    pub fn unconstrained(inputs: Vec<Input>, mode: TestMode) -> Space<'static> {
        Space { inputs, preconditions: Vec::new(), global_conds: Vec::new(), mode }
    }

    /// Whether the conditions admit `input` (and every `char` is a valid one).
    pub fn admits(&self, input: &[i128]) -> bool {
        let params = |b: &TermBase| input.get(b.arg()?).copied();
        let global = |i: usize| move |b: &TermBase| (*b == TermBase::Var).then(|| input[i]);
        let globals = self.global_conds.iter().all(|(i, c)| c.eval(&global(*i)) == Some(true));
        let within = self.inputs.iter().zip(input).all(|(x, v)| (x.interval.0..=x.interval.1).contains(v));
        within && globals && self.preconditions.iter().all(|c| c.eval(&params) == Some(true))
    }

    /// The intervals of the inputs, in order.
    pub fn intervals(&self) -> Vec<(i128, i128)> {
        self.inputs.iter().map(|i| i.interval).collect()
    }

    /// The number of combinations of the intervals (more than the inputs the conditions admit, if they restrict more
    /// than the bounds), if it fits into a `u128`.
    pub fn size(&self) -> Option<u128> {
        domain::combinations(&self.intervals())
    }

    /// The space in one line, for editors: "`n` in 0..=92, `flag` in false..=true; 186 combinations, every one
    /// runs" (the conditions may admit fewer combinations).
    pub fn summary(&self) -> String {
        let ranges: Vec<String> = self
            .inputs
            .iter()
            .map(|i| format!("`{}` in {}..={}", i.name, value_arg(i, i.interval.0), value_arg(i, i.interval.1)))
            .collect();
        let size = self.size();
        let limit = match self.mode {
            TestMode::Exhaustive => None,
            TestMode::Auto => Some(TestMode::AUTO_LIMIT),
            TestMode::Sample { count, .. } => Some(count),
        };
        let runs = match limit {
            Some(limit) if size.is_none_or(|n| n > u128::from(limit)) => {
                format!("the boundary values and a seeded sample run, {limit} in all")
            }
            _ => "every one runs".to_string(),
        };
        let size = size.map_or("more than 2^128".to_string(), |n| n.to_string());
        format!("{}; {size} combinations, {runs}", ranges.join(", "))
    }

    /// The cases to run, by the test's mode; an error message if `@test(exhaustive)` has too many to run.
    pub fn cases(&self) -> Result<Inputs, String> {
        let admits = |v: &[i128]| self.admits(v);
        let auto = TestMode::AUTO_LIMIT as usize;
        let plan = match self.mode {
            TestMode::Auto => Plan { exhaustive_limit: auto as u128, sample: auto, seed: Plan::DEFAULT_SEED },
            TestMode::Exhaustive => match self.size() {
                Some(n) if n <= EXHAUSTIVE_MAX => Plan { exhaustive_limit: n, sample: 0, seed: 0 },
                n => {
                    let n = n.map_or("more than 2^128".to_string(), |n| n.to_string());
                    return Err(format!(
                        "`@test(exhaustive)`: the inputs have {n} combinations, more than the {EXHAUSTIVE_MAX} that \
                         can run; narrow them with preconditions, or use `@test(sample = ..)`"
                    ));
                }
            },
            TestMode::Sample { count, seed } => {
                let count = usize::try_from(count).unwrap_or(usize::MAX);
                Plan { exhaustive_limit: count as u128, sample: count, seed: seed.unwrap_or(Plan::DEFAULT_SEED) }
            }
        };
        Ok(domain::inputs(&self.intervals(), &admits, plan))
    }
}

/// The kind of the input type `ty` and the range of its values; `None` for other types (the type checker reports
/// them).
fn kind(typed: &Typed, ty: TyId) -> Option<(Kind, (i128, i128))> {
    Some(match typed.types.kind(ty) {
        TyKind::Int(int) => (Kind::Int(*int), int.range()),
        TyKind::Bool => (Kind::Bool, (0, 1)),
        TyKind::Char => (Kind::Char, (0, 255)),
        TyKind::Enum { def, .. } => {
            let variants = &typed.enums.get(def)?.variants;
            let first_id = i128::from(typed.variant_ids.code(variants.first()?.def));
            let names: Vec<String> = variants.iter().map(|v| v.name.clone()).collect();
            let last = first_id + names.len() as i128 - 1;
            (Kind::Enum { variants: names, first_id }, (first_id, last))
        }
        _ => return None,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The summary names the inputs with their bounds as `--case` writes them, and which of them run.
    #[test]
    fn the_summary_shows_bounds_and_how_many_run() {
        let color = Kind::Enum { variants: vec!["Red".into(), "Green".into()], first_id: 4 };
        let inputs = vec![
            Input { name: "n".into(), kind: Kind::Int(IntTy::U32), interval: (0, 92) },
            Input { name: "flag".into(), kind: Kind::Bool, interval: (0, 1) },
            Input { name: "c".into(), kind: color, interval: (4, 5) },
        ];
        let space = Space::unconstrained(inputs.clone(), TestMode::Auto);
        let summary = "`n` in 0..=92, `flag` in false..=true, `c` in Red..=Green; 372 combinations, every one runs";
        assert_eq!(space.summary(), summary);
        let sampled = Space::unconstrained(inputs, TestMode::Sample { count: 100, seed: None });
        assert!(sampled.summary().ends_with("372 combinations, the boundary values and a seeded sample run, 100 in all"));
    }
}
