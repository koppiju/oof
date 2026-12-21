//! What the runs of one function show, and how the report says it: the smallest input that panicked (the
//! *witness*), the inputs below it that passed (or, for sampled inputs, the boundary the bisection found), and a
//! tightened bound if the failing inputs are exactly the end (or the start) of everything the precondition admits.

use super::Finding;
use super::bisect::Boundary;
use super::candidates::Candidate;
use crate::testing::runner::Outcome;
use crate::passes::resolver::Program;
use crate::utils::items::{def_module, item_path, short_location};

/// What a test run does not show (the end of every hint).
const NOT_A_PROOF: &str = "a test run, not a proof";

/// The index of the witness of `c` in its `outcomes` (in the order of its inputs; fewer if the budget ran out): the
/// smallest input that panicked.
pub(super) fn witness(c: &Candidate, outcomes: &[Outcome]) -> Option<usize> {
    let panicked = outcomes.iter().enumerate().filter(|(_, o)| matches!(o, Outcome::Panic { .. }));
    panicked.map(|(i, _)| i).min_by_key(|i| &c.inputs.values[*i])
}

/// The finding of the runs `outcomes` of `c`, if one of them panicked; with the `boundary` the bisection found below
/// a sampled witness.
pub(super) fn judge(
    program: &Program,
    c: &Candidate,
    outcomes: &[Outcome],
    boundary: Option<&Boundary>,
) -> Option<Finding> {
    let w = witness(c, outcomes)?;
    let Outcome::Panic { message, location } = boundary.map_or(&outcomes[w], |b| &b.outcome) else { return None };
    let name = item_path(program, c.def);
    let call = |args: &[i128]| {
        let args: Vec<String> = args.iter().map(i128::to_string).collect();
        format!("{name}({})", args.join(", "))
    };
    let witness = call(boundary.map_or(&c.inputs.values[w], |b| std::slice::from_ref(&b.failing)));
    let conds = preconditions(program, c);
    let mut line = format!("test run: `{witness}` panics here ({message}), although it meets {conds}");
    match boundary {
        Some(b) => {
            let sampled = c.inputs.values.len();
            line += &format!(
                "; the smallest failing input found among {sampled} sampled inputs, narrowed by bisection: `{}` passes",
                call(&[b.passing])
            );
        }
        None => line += &passed_below(c, outcomes, w).map(|p| format!("; {p}")).unwrap_or_default(),
    }
    let hint = match tightened(c, outcomes) {
        Some((bound, which)) => format!(
            "hint: `{bound}` would exclude it: of the {} inputs the precondition admits, exactly those {which} panic \
             ({NOT_A_PROOF})",
            c.inputs.values.len()
        ),
        None => {
            let which = match c.conds.len() {
                1 => "precondition so that it excludes",
                _ => "preconditions so that they exclude",
            };
            let ran = if c.inputs.exhaustive { "" } else { ": not every input ran" };
            format!("hint: strengthen the {which} `{witness}`, or handle that input ({NOT_A_PROOF}{ran})")
        }
    };
    Some(Finding { location: location.clone(), function: name, message: message.clone(), lines: vec![line, hint] })
}

/// "the precondition `n <= 100` (main.oof:5:22)", or "the preconditions ..." of several parameters.
fn preconditions(program: &Program, c: &Candidate) -> String {
    let module = def_module(program, c.def);
    let conds: Vec<String> = c
        .conds
        .iter()
        .map(|cond| {
            let (file, line, col) = short_location(program, module, cond.span.lo);
            format!("`{}` ({file}:{line}:{col})", cond.text)
        })
        .collect();
    let noun = if conds.len() == 1 { "the precondition" } else { "the preconditions" };
    format!("{noun} {}", conds.join(" and "))
}

/// Which inputs below the witness `w` passed, if all of them ran and did: an interval of a single parameter's values
/// if they are contiguous, otherwise how many.
fn passed_below(c: &Candidate, outcomes: &[Outcome], w: usize) -> Option<String> {
    let values = &c.inputs.values;
    let below: Vec<usize> = (0..values.len()).filter(|i| values[*i] < values[w]).collect();
    let all_passed = below.iter().all(|i| outcomes.get(*i) == Some(&Outcome::Pass));
    if below.is_empty() || !all_passed {
        return None;
    }
    let singles: Vec<i128> = below.iter().filter_map(|i| single(&values[*i])).collect();
    let contiguous = singles.len() == below.len() && singles.windows(2).all(|p| p[0] + 1 == p[1]);
    Some(match (c.inputs.exhaustive && contiguous, below.len()) {
        (true, 1) => format!("the input {} passes", singles[0]),
        (true, _) => format!("the inputs {}..={} pass", singles[0], singles[singles.len() - 1]),
        (false, 1) => "the smaller input tried passes".to_string(),
        (false, n) => format!("the {n} smaller inputs tried pass"),
    })
}

/// The bound that excludes exactly the inputs that panicked, for a single parameter whose admitted inputs all ran
/// (without timeouts or crashes) and failed exactly at the end (`n <= last passing`) or the start
/// (`n >= first passing`), with which inputs failed ("above 93").
fn tightened(c: &Candidate, outcomes: &[Outcome]) -> Option<(String, String)> {
    let [(param, _)] = c.params.as_slice() else { return None };
    let values = &c.inputs.values;
    if !c.inputs.exhaustive || outcomes.len() != values.len() {
        return None;
    }
    let failed: Vec<bool> = outcomes
        .iter()
        .map(|o| match o {
            Outcome::Pass => Some(false),
            Outcome::Panic { .. } => Some(true),
            Outcome::Timeout | Outcome::Crash => None,
        })
        .collect::<Option<_>>()?;
    let first_failed = failed.iter().position(|f| *f)?;
    let last_failed = failed.iter().rposition(|f| *f)?;
    let all_between = failed[first_failed..=last_failed].iter().all(|f| *f);
    if !all_between || (first_failed == 0 && last_failed == failed.len() - 1) {
        return None;
    }
    match first_failed {
        0 => {
            let first_passing = single(&values[last_failed + 1])?;
            Some((format!("{param} >= {first_passing}"), format!("below {first_passing}")))
        }
        _ if last_failed == failed.len() - 1 => {
            let last_passing = single(&values[first_failed - 1])?;
            Some((format!("{param} <= {last_passing}"), format!("above {last_passing}")))
        }
        _ => None,
    }
}

/// The value of an input of one parameter.
fn single(input: &[i128]) -> Option<i128> {
    match input {
        [v] => Some(*v),
        _ => None,
    }
}
