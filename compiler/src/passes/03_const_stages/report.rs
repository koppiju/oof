//! The diagnostics of compile-time evaluation (D238). Each says why the value is needed at compile time, labels the
//! code that prevents it, and gives a hint.

use super::sites::{Site, SiteKind};
use super::evaluable::NotEvaluable;
use super::stage::Failure;
use crate::datastructures::ir::ast::StaticItem;
use crate::datastructures::span::Span;
use crate::datastructures::types::def::ModuleId;
use crate::interpreter::Stop;
use crate::utils::diag::Diag;

/// `@const` on a mutable global (the module is filled in by the caller).
pub(super) fn mutable_const(attr: Span, s: &StaticItem) -> Diag {
    let name = &s.name.name;
    Diag::error(ModuleId(0), s.name.span, format!("`{name}` is mutable, so it cannot be `@const`"))
        .local_label(attr, "`@const` asks for a value computed at compile time")
        .note("a `mut`, `sync` or `@tls` global changes while the program runs; its value is no constant")
        .hint(format!("remove `@const`, or declare `{name}` without the modifier"))
}

/// `@const` on a global whose type compile-time evaluation does not compute (the module is filled in by the caller).
pub(super) fn unsupported_const_type(attr: Span, s: &StaticItem) -> Diag {
    let name = &s.name.name;
    Diag::error(ModuleId(0), s.ty.span, format!("the value of `{name}` cannot be computed at compile time"))
        .local_label(attr, "`@const` asks for a value computed at compile time")
        .note("compile-time evaluation computes integers and `char`s in this version (0.0.17)")
        .hint(format!("give `{name}` an integer type, or remove `@const` to compute it when the program starts"))
}

/// Why the value of `site` is needed at compile time, for the label at the site.
fn needed_because(site: &Site) -> String {
    match &site.kind {
        SiteKind::Length => "an array length is computed at compile time".to_string(),
        SiteKind::ConstArg => "a value given for a const parameter is computed at compile time".to_string(),
        SiteKind::Global { name, .. } => format!("`@const` asks for the value of `{name}` at compile time"),
        SiteKind::Assert => "a module-level `assert` is checked at compile time".to_string(),
    }
}

/// `d` with the code that prevents the evaluation: where it is, and the calls that reach it.
fn prevented(d: Diag, n: &NotEvaluable) -> Diag {
    let calls = n.chain.iter().map(|f| format!("`{f}`")).collect::<Vec<_>>().join(", which calls ");
    let who = if calls.is_empty() { "the expression".to_string() } else { format!("it calls {calls}, which") };
    d.label(n.at.0, n.at.1, format!("this {}", n.what)).note(format!("{who} {}", n.what))
}

/// The value of `site` could not be computed: `failure` says why.
pub(super) fn failed(site: &Site, failure: &Failure) -> Diag {
    let msg = match &site.kind {
        SiteKind::Global { name, .. } => format!("the value of `{name}` cannot be computed at compile time"),
        SiteKind::Assert => "this static assertion cannot be evaluated at compile time".to_string(),
        _ => "this value cannot be computed at compile time".to_string(),
    };
    let d = Diag::error(site.module, site.span, msg).local_label(site.span, needed_because(site));
    match failure {
        Failure::NotEvaluable(n) => prevented(d, n).hint(
            "compile-time evaluation runs only code without `extern` functions, `unsafe`, shared storage, \
                       tasks and globals computed at run time; compute the value without it",
        ),
        Failure::OnlyAtRunTime(n) => {
            let d = prevented(d, n).note(
                "what only a run of the program has (its arguments, the environment, files, the clock, random numbers, \
                 addresses) is not there while the program is compiled",
            );
            match &site.kind {
                SiteKind::Global { name, .. } => {
                    d.hint(format!("remove `@const`: `{name}` is then computed when the program starts"))
                }
                SiteKind::Length => {
                    d.hint("use a growable array, whose length may be computed at run time, or give a constant length")
                }
                SiteKind::ConstArg => d.hint("give a constant, or pass the value to a function or field at run time"),
                SiteKind::Assert => d.hint("check the condition at run time, with `assume` in a function"),
            }
        }
        Failure::Stopped(Stop::Limit(msg)) => d
            .note(format!("the evaluation {msg}"))
            .hint("make sure the computation ends, or compute a value that needs fewer steps and less memory"),
        Failure::Stopped(Stop::Panic(text)) => d
            .note(format!("the evaluation panicked: {}", panic_message(text)))
            .hint("change the arguments so that the computation does not panic"),
        Failure::Io(what) => d
            .note(format!("the computation tried {what}: compile-time evaluation has no input and output"))
            .hint("compute the value without input and output (print it at run time instead)"),
        Failure::Stopped(Stop::Exit(status)) => d
            .note(format!("the computation ended the process (exit status {status})"))
            .hint("return the value instead of exiting"),
        Failure::Stopped(stop) => d
            .note(format!("the evaluation stopped: {}", stop.message().trim_start_matches("error: ").trim_end()))
            .hint("compute the value with what the interpreter runs, or at run time"),
    }
}

/// The message of a panic as the runtime writes it (`panic: msg\n  at file:line:col`), without the location (which
/// lies in the function the compiler added).
fn panic_message(text: &str) -> &str {
    let first = text.lines().next().unwrap_or_default();
    first.strip_prefix("panic: ").unwrap_or(first)
}

/// A static assertion that is false.
pub(super) fn assertion_failed(site: &Site) -> Diag {
    Diag::error(site.module, site.span, "static assertion failed")
        .local_label(site.span, "this condition is false")
        .note("a module-level `assert` is checked while the program is compiled")
        .hint("change the constants it compares, or the assertion")
}

/// The sites `cycle` (in order: each needs the next, the last the first) depend on each other. `owners` names the
/// unit containing each.
pub(super) fn cycle(cycle: &[&Site], owners: &[String]) -> Diag {
    let first = cycle[0];
    let mut d = Diag::error(first.module, first.span, "these values computed at compile time depend on each other");
    for (i, site) in cycle.iter().enumerate() {
        let next = (i + 1) % cycle.len();
        let msg = if cycle.len() == 1 {
            format!("computing this needs `{}`, which contains it", owners[next])
        } else {
            format!("computing this needs `{}`, which contains the next value of the cycle", owners[next])
        };
        d = d.label(site.module, site.span, msg);
    }
    d.note("a value is computed before the code that uses it is compiled; in a cycle, each needs another one first")
        .hint("break the cycle: compute one of the values without the others, e.g. with a literal")
}
