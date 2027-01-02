//! The errors of the condition obligations that are not proven (D87). The primary place is the condition where it
//! is the subject — a postcondition, a loop invariant — and otherwise the code that must establish it (a call, a
//! construction, an assignment, `ensure`); the other one is a label. The verdict decides the words and the hints:
//!
//! - *refuted* ([`Truth::Fails`]: the facts contradict the condition; or a [`Example`]: inputs for which it fails):
//!   "does not hold" (or "never holds"), with the inputs, and hints that change the code or the condition — not
//!   `assume`, which would only panic;
//! - *unknown*: "is not known to hold", with the hints that establish it (a test, `assume`) or check it at run time.
//!   A precondition at a call that is not known to hold is no error but a reported runtime check (D-2026-12-22l,
//!   [`unproven_precondition`]): the error is the one static mode reports in its place.

use super::entail::Truth;
use super::{Failed, OpenCondition, UnprovenPrecondition};
use crate::datastructures::instrumentation::{Insertion, Reason, ReasonKind, Remedy};
use crate::datastructures::ir::mir::{
    Body, Change, CondObligation, InvariantSite, ObligationReason, Place, TerminatorKind,
};
use crate::datastructures::span::Span;
use crate::datastructures::types::conditions::{CondExpr, Term};
use crate::datastructures::types::def::{DefId, ModuleId};
use crate::passes::hbc::dataflow::loop_heads;
use crate::passes::hbc::types::TypeRel;
use crate::passes::mir_build::is_lifted;
use crate::passes::resolver::Program;
use crate::utils::diag::{Diag, Edit, Fix};
use crate::utils::items::def_module;

/// What the compiler proves a condition from, for the errors of the conditions it does not prove.
const HOW_PROVEN: &str = "the compiler proves a condition from the values computed before it, from tests, `ensure` and \
                          `assume` on the way to it, from the conditions of parameters, variables and fields, from loop \
                          invariants, and from the postconditions of called functions";

/// Why static mode reports an unproven precondition as an error (D-2026-12-22l).
const CHECKED_OTHERWISE: &str = "without static (or strict) mode, the compiler would check this precondition at run time \
                                 before the call (a panic if it does not hold) and list the check in the report";

/// The note of a condition that compares floats: why float arithmetic rarely establishes one.
const FLOAT_NOTE: &str = "float arithmetic rounds: a tiny result becomes 0 (underflow), a huge one infinity \
                          (overflow), and infinity and NaN pass through (`x / inf` is 0); float conditions are never \
                          proven from arithmetic";

/// Inputs for which a condition fails, as an error shows them: the names with the values written as in the source.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) struct Example {
    /// the parameters the condition depends on, with the values the solver chose
    pub inputs: Vec<(String, String)>,
    /// the values these inputs determine at the obligation: the result ([`Example::RESULT`]), variables it reads
    pub determined: Vec<(String, String)>,
    /// the function has preconditions, which admit the inputs
    pub preconditions: bool,
    /// the same inputs with their values
    pub chosen: Vec<(String, i128)>,
    /// no path from the start of the function returns without passing the obligation
    pub reached: bool,
}

impl Example {
    /// The name of the result among [`Example::determined`].
    pub const RESULT: &'static str = "<result>";

    /// The counterexample of the condition `text` of `function`, whose values the solver knows only in part.
    fn words(&self, text: &str, function: &str) -> Counterexample {
        let result = self.determined.iter().find(|(n, _)| n == Self::RESULT);
        Counterexample {
            inputs: self.inputs.clone(),
            result: result.map(|(_, v)| (function.to_string(), v.clone())),
            text: text.to_string(),
            with_values: None,
        }
    }

    /// The note that shows the example of a precondition check: `it fails for x = 0 (allowed by the preconditions)`.
    fn note(&self) -> Option<String> {
        let values = self.inputs.iter().chain(&self.determined).map(|(n, v)| format!("{n} = {v}"));
        let allowed = if self.preconditions && !self.inputs.is_empty() { " (allowed by the preconditions)" } else { "" };
        let values: Vec<String> = values.collect();
        (!values.is_empty()).then(|| format!("it fails for {}{allowed}", values.join(", ")))
    }
}

/// Inputs for which a condition fails, as the counterexample of its error says it.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct Counterexample {
    /// the parameters with their values
    pub inputs: Vec<(String, String)>,
    /// for a postcondition, the function and its result
    pub result: Option<(String, String)>,
    /// the condition, and with the values it had
    pub text: String,
    pub with_values: Option<String>,
}

impl Counterexample {
    /// `for `price = 401`, `count = 10` the result is 4010, and `4010 <= 4000` is false`.
    pub(crate) fn words(&self) -> String {
        let inputs: Vec<String> = self.inputs.iter().map(|(n, v)| format!("`{n} = {v}`")).collect();
        let inputs = if inputs.is_empty() { String::new() } else { format!("for {} ", inputs.join(", ")) };
        let result = self.result.as_ref().map(|(function, r)| match inputs.is_empty() {
            true => format!("`{function}` returns {r}"),
            false => format!("the result is {r}"),
        });
        let text = &self.text;
        let outcome = match (result, &self.with_values) {
            (Some(result), Some(values)) => format!("{result}, and `{values}` is false"),
            (Some(result), None) => format!("{result}, but the postcondition requires `{text}`"),
            (None, Some(values)) if values != text => format!("the condition `{text}` is `{values}`, which is false"),
            (None, _) => format!("the condition `{text}` is false"),
        };
        format!("{inputs}{outcome}")
    }
}

/// The error of the obligation `failed` of the body `body`: as it is shown without a run of the function, and the
/// condition for the search of inputs that a run confirms (`crate::counterexamples`; [`OpenCondition::diag`] is not
/// set yet). `destructors`: the body runs user destructors.
pub(super) fn condition_error(
    rel: &TypeRel,
    program: &Program,
    body: &Body,
    failed: &Failed,
    destructors: bool,
) -> (Diag, Option<OpenCondition>) {
    let owner = body.owner;
    let unproven = Diag { undecided: failed.undecided, ..diagnostic(rel, program, owner, failed, destructors, None) };
    // what the destructors at the end change is not seen where the condition is evaluated
    let returned = matches!(failed.o.reason, ObligationReason::Return { .. });
    if destructors && returned && !reads_only_locals(&failed.o.cond) {
        return (unproven, None);
    }
    let sig = rel.tcx.typed.fns.get(&owner);
    let inputs = failed.example.as_ref().map_or(sig.is_some_and(|s| !s.params.is_empty()), |e| !e.inputs.is_empty());
    let refuted = diagnostic(rel, program, owner, failed, destructors, Some(inputs));
    let known = failed.example.as_ref().filter(|e| e.reached && failed.truth != Truth::Fails && is_straight(body));
    let shown = match known {
        Some(e) => refuted.clone().counterexample(&e.words(&failed.o.text, &owner_name(program, owner)).words()),
        None => unproven.clone(),
    };
    let candidate = failed.example.as_ref().map(|e| e.chosen.clone());
    let (span, text) = (failed.span, failed.o.text.clone());
    (shown, Some(OpenCondition { owner, span, text, candidate, diag: 0, refuted, unproven }))
}

/// Whether the condition `c` reads only whole variables and the result, which no other code can reach.
fn reads_only_locals(c: &CondExpr<Place>) -> bool {
    let mut only_locals = true;
    c.map_terms::<()>(&mut |base, path, ty| {
        only_locals &= base.global.is_none() && base.projection.is_empty() && path.is_empty();
        Term::Place { base: (), path: Vec::new(), ty }
    });
    only_locals
}

/// Whether nothing in `body` runs again or calls a function: what its facts say about its end is what a run does,
/// unless an operation before it panics.
fn is_straight(body: &Body) -> bool {
    let calls = body.blocks.iter().any(|bb| matches!(bb.terminator.kind, TerminatorKind::Call { .. }));
    !calls && !loop_heads(body).contains(&true)
}

/// The precondition check of the unknown obligation `failed` of a call in the body of `owner` (`destructors`: the
/// body runs user destructors): why it is not proven, with how to remove it, and the error static mode reports.
pub(super) fn unproven_precondition(
    rel: &TypeRel,
    program: &Program,
    owner: DefId,
    failed: &Failed,
    destructors: bool,
) -> UnprovenPrecondition {
    let text = &failed.o.text;
    let detail = failed.example.as_ref().and_then(Example::note).unwrap_or_else(|| {
        format!(
            "nothing the compiler knows at the call (the tests before it, the preconditions of `{}`, constants) \
             implies it",
            owner_name(program, owner)
        )
    });
    let module = def_module(program, owner);
    let insertion = guard(&program.module(module).source, failed.span, text)
        .map(|(span, code)| Insertion { title: guard_title(text), at: span.lo, text: code, replaced: span.hi - span.lo });
    let hint = format!(
        "test the condition before the call (`if {text} {{ .. }}`), or add it to the preconditions of `{}` so that \
         its callers establish it; `@static(contract)` on `{}` turns the check into an error that requires a proof.",
        owner_name(program, owner),
        owner_name(program, owner),
    );
    let inputs = failed.example.as_ref().map(|e| !e.inputs.is_empty());
    let error = diagnostic(rel, program, owner, failed, destructors, inputs);
    let error = match failed.example.as_ref().and_then(Example::note) {
        Some(note) => error.note(note),
        None => error,
    };
    // (an `assume` of a call would not speak about the value that the argument then has)
    let condition = (!text.contains('(')).then(|| text.clone());
    let reason = Reason::new(ReasonKind::UnprovenPrecondition, detail).remedy(Some(Remedy { hint, insertion })).condition(condition);
    let refuted = false_precondition(program, owner, failed);
    UnprovenPrecondition { reason, error: error.note(CHECKED_OTHERWISE), refuted }
}

/// The error of the precondition `failed` of a call in the body of `owner` that is false for its constant arguments.
fn false_precondition(program: &Program, owner: DefId, failed: &Failed) -> Diag {
    let (subject, declared, declared_label) = subject(failed.o);
    let d = Diag::error(def_module(program, owner), failed.span, format!("{subject} is false"));
    let d = match declared {
        Some((m, at)) => d.label(m, at, declared_label),
        None => d.note("the condition is part of the type of the function pointer"),
    };
    d.note("the arguments that the condition reads are constants, so the compiler evaluated it")
        .hint(refuted_hint(&failed.o.reason, owner_name(program, owner), false))
}

/// The error of the obligation `failed` of the body of `owner`; `destructors`: the body runs user destructors;
/// `refuted`: a counterexample is shown with it, which has inputs if `Some(true)`.
fn diagnostic(
    rel: &TypeRel,
    program: &Program,
    owner: DefId,
    failed: &Failed,
    destructors: bool,
    refuted: Option<bool>,
) -> Diag {
    let Failed { span, o, truth, .. } = failed;
    let (span, truth) = (*span, *truth);
    let module = def_module(program, owner);
    let source = &program.module(module).source;
    let (subject, declared, declared_label) = subject(o);
    let verdict = match (truth, refuted) {
        (Truth::Fails, _) => "never holds",
        (_, Some(_)) => "does not hold",
        _ => "is not known to hold",
    };
    let at = site_words(&o.reason);
    let msg = if at.is_empty() { format!("{subject} {verdict}") } else { format!("{subject} {verdict} {at}") };
    // a postcondition or an invariant is the subject: the error is there, the code that breaks it is a label
    let site = match &o.reason {
        ObligationReason::Return { .. } => Some(returns_label(source, span)),
        ObligationReason::Invariant { site, .. } => Some(invariant_label(*site).to_string()),
        _ => None,
    };
    let mut d = match (&site, declared) {
        (Some(site), Some((m, at))) => Diag::error(m, at, msg).label(module, span, site.clone()),
        (_, Some((m, at))) => Diag::error(module, span, msg).label(m, at, declared_label),
        (_, None) => Diag::error(module, span, msg),
    };
    if declared.is_none() && matches!(o.reason, ObligationReason::Call { .. }) {
        d = d.note("the condition is part of the type of the function pointer");
    }
    if truth == Truth::Fails && refuted.is_none() {
        d = d.note(match site.is_some() {
            true => "the facts the compiler knows there contradict the condition: it fails whenever that code runs",
            false => "the facts the compiler knows at this point contradict the condition: it fails whenever this code runs",
        });
    }
    if o.cond.any_comparand(&|t| rel.is_float_term(t)) {
        d = d.note(FLOAT_NOTE);
    }
    if truth == Truth::Fails || refuted.is_some() {
        return d.hint(refuted_hint(&o.reason, owner_name(program, owner), refuted == Some(true)));
    }
    let d = d.note(HOW_PROVEN);
    let d = match o.cond.has_arithmetic() {
        true => d.note(
            "a computed term such as `n * n` is known where the same value was computed before on every path (by a \
             test or an `assume` of the condition), or as a constant offset of a known value (`i + 1`); its result \
             must also be shown to fit into its type, since the function computes it without checks",
        ),
        false => d,
    };
    unknown_hints(rel, program, owner, failed, d, destructors)
}

/// The name of the function `owner`, for hints.
fn owner_name(program: &Program, owner: DefId) -> String {
    program.def(owner).name.clone()
}

/// Where the condition must hold, at the end of the message ("" where a label shows it: a return).
fn site_words(reason: &ObligationReason) -> &'static str {
    match reason {
        ObligationReason::Call { .. } | ObligationReason::Ensure | ObligationReason::Assumed { .. } => "here",
        ObligationReason::Write { change, .. } | ObligationReason::Field { change, .. } => match change {
            Change::Construction => "here",
            Change::Assignment => "after this assignment",
            Change::Take => "after the value is taken here, which leaves `none`",
        },
        ObligationReason::Return { .. } => "",
        ObligationReason::Invariant { site, .. } => invariant_site(*site).0,
    }
}

/// The label of the return at `span`: `returns `a + b` here` (the returned expression, if it is short).
fn returns_label(source: &str, span: Span) -> String {
    let text = source.get(span.lo..span.hi).unwrap_or("").trim();
    let text = text.strip_prefix("return").map_or(text, str::trim);
    match !text.is_empty() && text.len() <= 40 && !text.contains('\n') {
        true => format!("returns `{text}` here"),
        false => "the function returns here".to_string(),
    }
}

/// The label of the place where a loop invariant must hold.
fn invariant_label(site: InvariantSite) -> &'static str {
    match site {
        InvariantSite::Entry => "the loop starts here",
        InvariantSite::Iteration { by_continue: true } => "this `continue` starts the next iteration",
        InvariantSite::Iteration { by_continue: false } => "an iteration ends here",
        InvariantSite::Head => unreachable!("the invariant at the loop's head is assumed, never decided"),
    }
}

/// The hint of a condition that may not hold for the `none` that taking a value leaves.
const HINT_TAKE: &str = "match a link to the optional, which leaves the value in place (`if some(v) = &o { .. }`), take \
                         the value of a clone (`.clone()`, if the type implements `Clone`), or declare a condition that \
                         `none` satisfies";

/// The hint of a refuted condition: change the code or the condition (`assume` would only fail at run time).
/// `inputs`: it depends on the inputs of the function whether the condition fails.
fn refuted_hint(reason: &ObligationReason, owner: String, inputs: bool) -> String {
    match reason {
        ObligationReason::Call { .. } if inputs => {
            format!("pass values that satisfy the condition, or add it to the preconditions of `{owner}`")
        }
        ObligationReason::Call { .. } => "pass values that satisfy the condition".into(),
        ObligationReason::Write { change: Change::Take, .. } | ObligationReason::Field { change: Change::Take, .. } => {
            HINT_TAKE.into()
        }
        ObligationReason::Field { change: Change::Construction, .. } if inputs => {
            format!("construct it from values that satisfy the condition, or add it to the preconditions of `{owner}`")
        }
        ObligationReason::Field { change: Change::Construction, .. } => {
            "construct it from values that satisfy the condition".into()
        }
        ObligationReason::Write { .. } | ObligationReason::Field { .. } => "assign a value that satisfies the condition".into(),
        ObligationReason::Return { .. } => "weaken the postcondition, or strengthen the preconditions so that every input \
                                            they admit gives a result that satisfies it"
            .into(),
        ObligationReason::Ensure | ObligationReason::Assumed { .. } => "correct the code before it, or the condition".into(),
        ObligationReason::Invariant { site, .. } => invariant_site(*site).1.into(),
    }
}

/// The hints of a condition that is not known to hold: establish it (a test, `assume`) or check it at run time.
fn unknown_hints(rel: &TypeRel, program: &Program, owner: DefId, failed: &Failed, d: Diag, destructors: bool) -> Diag {
    let Failed { span, o, .. } = failed;
    let (span, text) = (*span, &o.text);
    let module = def_module(program, owner);
    let source = &program.module(module).source;
    let static_mode = rel.tcx.typed.fns.get(&owner).is_some_and(|s| s.static_mode.forbids_assume());
    // a postcondition or a loop invariant can be checked at run time instead (D-2026-12-21j)
    let clause_fix = |declared: (ModuleId, Span)| {
        let source = &program.module(declared.0).source;
        let keyword = source.get(..declared.1.lo)?.trim_end().len().checked_sub("ensure".len())?;
        let keyword = Span::new(keyword, keyword + "ensure".len());
        (!static_mode).then(|| assume_instead(source, keyword)).flatten()
    };
    let assume = if static_mode { "" } else { " or `assume`" };
    let with_fix = |d: Diag, fix: Option<Fix>| match fix {
        Some(f) => d.fix(f),
        None => d,
    };
    match &o.reason {
        ObligationReason::Ensure => ensure_hints(d, source, span, text, static_mode),
        ObligationReason::Invariant { site, declared } => with_fix(invariant_hints(d, *site, static_mode), clause_fix(*declared)),
        ObligationReason::Write { change: Change::Take, .. } | ObligationReason::Field { change: Change::Take, .. } => {
            d.hint(HINT_TAKE)
        }
        ObligationReason::Field { field, change, .. } => {
            let mut places = o.places();
            places.dedup();
            d.hint(field_hint(field, *change == Change::Construction, places.len() > 1, static_mode))
        }
        ObligationReason::Return { func, declared } => {
            let d = match destructors {
                true => d.note(
                    "the function runs destructors, which may change what links reach after this return: the \
                     postcondition is proven without the facts about such values",
                ),
                false => d,
            };
            let d = d.hint(format!(
                "compute the result into a variable first, establish the condition on it (a test `if ..`{assume}, \
                 with the variable in place of `{func}`) and then return it"
            ));
            with_fix(d, clause_fix(*declared))
        }
        ObligationReason::Write { var, .. } => {
            let d = d.hint(format!(
                "compute the new value into a variable without a condition first, establish the condition on it (a test \
                 `if ..`{assume}) and then assign it to `{var}`"
            ));
            match is_lifted(program, owner) {
                true => d.hint(format!(
                    "a lambda is checked on its own, without what is known about the other parts of `{var}`: assign the \
                     whole value at once, or write the part outside of the lambda"
                )),
                false => d,
            }
        }
        // the error static mode reports for a precondition check (D-2026-12-22l)
        ObligationReason::Call { .. } => {
            let d = d.hint(format!(
                "test the condition first (`if {text} {{ .. }}`), or add it to the preconditions of `{}` so that its \
                 callers establish it",
                owner_name(program, owner)
            ));
            with_fix(d, guard_fix(source, span, text))
        }
        ObligationReason::Assumed { .. } if static_mode => {
            let d = d.hint(format!("test the condition first: `if {text} {{ .. }}` (static mode forbids `assume`)"));
            with_fix(d, guard_fix(source, span, text))
        }
        ObligationReason::Assumed { .. } => {
            let d = d.hint(format!(
                "test the condition first (`if {text} {{ .. }}`), or write `assume {text}` before it: a runtime check \
                 that the report lists"
            ));
            with_fix(d.fix(assume_fix(source, span, text)), guard_fix(source, span, text))
        }
    }
}

/// Where a loop invariant must hold (the end of the message, D215), and how to make it hold where it does not.
fn invariant_site(site: InvariantSite) -> (&'static str, &'static str) {
    match site {
        InvariantSite::Entry => ("when the loop starts", "establish the invariant before the loop, or weaken it"),
        InvariantSite::Iteration { by_continue: true } => (
            "at this `continue`, where the next iteration starts",
            "restore the invariant before the `continue`, or weaken it",
        ),
        InvariantSite::Iteration { by_continue: false } => (
            "at the end of an iteration",
            "restore the invariant before the end of the body, or weaken it",
        ),
        InvariantSite::Head => unreachable!("the invariant at the loop's head is assumed, never decided"),
    }
}

/// The notes and hints of an unproven `ensure` at `span` with the condition `text` (D215).
fn ensure_hints(d: Diag, source: &str, span: Span, text: &str, static_mode: bool) -> Diag {
    let d = d.note("`ensure` is never checked at run time: the compiler must prove its condition where it is written");
    if static_mode {
        return d.hint(format!("test the condition first: `if {text} {{ .. }}` (static mode forbids `assume`)"));
    }
    let d = d.hint(format!(
        "test the condition first (`if {text} {{ .. }}`), or check it at run time with `assume {text}`, which the \
         report lists"
    ));
    match assume_instead(source, Span::new(span.lo, span.lo + "ensure".len())) {
        Some(f) => d.fix(f),
        None => d,
    }
}

/// The fix that replaces the keyword `ensure` at `keyword` by `assume`, which checks the condition at run time
/// (D104, D-2026-12-21j); `None` if `keyword` is not that keyword.
fn assume_instead(source: &str, keyword: Span) -> Option<Fix> {
    (source.get(keyword.lo..keyword.hi) == Some("ensure")).then(|| Fix {
        title: "check it at run time: replace `ensure` by `assume`".into(),
        edits: vec![Edit { span: keyword, text: "assume".into() }],
    })
}

/// The notes and hints of an unproven loop invariant at `site` (D215).
fn invariant_hints(d: Diag, site: InvariantSite, static_mode: bool) -> Diag {
    let d = match site {
        InvariantSite::Entry => d.note(
            "an invariant must hold before the first iteration and be kept by every iteration; then it holds at the \
             head of the loop and after it",
        ),
        _ => d.note(
            "the compiler assumes the invariant at the head of the loop and proves it again where an iteration ends, \
             from what it knows on that path; a write through a link, a call that may write and a move end what it \
             knew about the values they may change. In a `for` loop over a range, the loop's variable means the value \
             of the next iteration there",
        ),
    };
    let establish = match static_mode {
        true => "a test `if ..`; static mode forbids `assume`",
        false => "a test `if ..`, or `assume ..`, a runtime check the report lists",
    };
    d.hint(format!("{}: e.g. with {establish}", invariant_site(site).1))
}

/// What the obligation `o` is about (`the precondition `x != 0` of `div``), where its condition is declared (`None`:
/// in the type of a function pointer) and the label of that declaration.
pub(super) fn subject(o: &CondObligation) -> (String, Option<(ModuleId, Span)>, String) {
    let text = &o.text;
    match &o.reason {
        ObligationReason::Call { callee, param, declared, .. } => (
            format!("the precondition `{text}` of `{callee}`"),
            *declared,
            format!("the precondition of `{param}` is declared here"),
        ),
        ObligationReason::Write { var, declared, .. } => (
            format!("the condition `{text}` of `{var}`"),
            Some(*declared),
            format!("the condition of `{var}` is declared here"),
        ),
        ObligationReason::Field { field, declared, .. } => (
            format!("the condition `{text}` of the field `{field}`"),
            Some(*declared),
            format!("the condition of `{field}` is declared here"),
        ),
        ObligationReason::Return { func, declared } => (
            format!("the postcondition `{text}` of `{func}`"),
            Some(*declared),
            "the postcondition is declared here".to_string(),
        ),
        ObligationReason::Ensure => (format!("the condition `{text}` of `ensure`"), None, String::new()),
        ObligationReason::Assumed { .. } => (format!("the assumed condition `{text}`"), None, String::new()),
        ObligationReason::Invariant { declared, .. } => (
            format!("the loop invariant `{text}`"),
            Some(*declared),
            "the invariant is declared here".to_string(),
        ),
    }
}

/// The hint of an unproven obligation of the condition of the field `field` (`Point.x`) at a construction or after
/// a write; `several`: the condition reads several fields.
fn field_hint(field: &str, construction: bool, several: bool, static_mode: bool) -> String {
    let establish = match static_mode {
        true => "test it first (`if ..`; static mode forbids `assume`)",
        false => "test it first (`if ..`) or `assume` it: a runtime check that the report lists",
    };
    let strukt = field.split('.').next().unwrap_or(field);
    match (construction, several) {
        (true, _) => format!("pass values that satisfy the condition: {establish}"),
        (false, false) => format!("assign a value that satisfies the condition: {establish}"),
        (false, true) => format!(
            "the condition relates several fields: write them together, as a whole (`p = {strukt}(..)`) or jointly \
             (`p.a, p.b = ..`), with values that satisfy it; or {establish}"
        ),
    }
}

/// The fix that inserts `assume <text>` on a line of its own before the line of `span`, or, if that line starts with the
/// closing quotes of a text over several lines, before the line where the text starts.
fn assume_fix(source: &str, span: Span, text: &str) -> Fix {
    let (mut start, mut indent) = line_start(source, span.lo);
    while source[start..].starts_with("\"\"\"")
        && let Some(opening) = source[..start].rfind("\"\"\"")
    {
        (start, indent) = line_start(source, opening);
    }
    let edit = Edit { span: Span::new(start, start), text: format!("assume {text}\n{indent}") };
    Fix { title: format!("insert `assume {text}`"), edits: vec![edit] }
}

/// The fix that guards the statement on the line of `span` with `if <text> { .. }` ([`guard`]).
fn guard_fix(source: &str, span: Span, text: &str) -> Option<Fix> {
    let (span, code) = guard(source, span, text)?;
    Some(Fix { title: guard_title(text), edits: vec![Edit { span, text: code }] })
}

/// The title of the fix that guards a call with `if <text>`.
fn guard_title(text: &str) -> String {
    format!("guard the call with `if {text}`")
}

/// The statement on the line of `span` guarded with `if <text> { .. }`: the span of the statement and the code that
/// replaces it, if the statement is all of the line and declares nothing (a declaration inside the `if` would end
/// with it).
fn guard(source: &str, span: Span, text: &str) -> Option<(Span, String)> {
    let (start, _) = line_start(source, span.lo);
    let end = source[span.lo..].find('\n').map_or(source.len(), |i| span.lo + i);
    let statement = source[start..end].trim_end();
    let simple = !statement.contains(":=")
        && !statement.starts_with("return")
        && !statement.ends_with('{')
        && span.hi <= start + statement.len()
        && !statement.contains("//")
        // a line of a text over several lines, or the one after it
        && !statement.contains("\"\"\"");
    simple.then(|| (Span::new(start, start + statement.len()), format!("if {text} {{ {statement} }}")))
}

/// The position of the first non-blank character of the line containing `pos`, and the indentation before it.
fn line_start(source: &str, pos: usize) -> (usize, &str) {
    let line = source[..pos].rfind('\n').map_or(0, |i| i + 1);
    let indent = &source[line..pos];
    let width = indent.len() - indent.trim_start_matches([' ', '\t']).len();
    (line + width, &source[line..line + width])
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn fixes_leave_texts_over_several_lines_alone() {
        let source = "{\n    f(\"\"\"\n      a\n      \"\"\", x / y)\n}\n";
        let at = source.find("x / y").unwrap();
        let fix = assume_fix(source, Span::new(at, at + 5), "y != 0");
        let line = source.find("f(").unwrap();
        assert_eq!((fix.edits[0].span, &fix.edits[0].text[..]), (Span::new(line, line), "assume y != 0\n    "));
        assert!(guard_fix(source, Span::new(at, at + 5), "y != 0").is_none());
    }
}
