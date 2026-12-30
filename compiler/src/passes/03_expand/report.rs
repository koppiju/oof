//! The diagnostics of running generators (D239). Each names the generator and the `@impl(..)` that ran it, says why
//! nothing was generated, and gives a hint.

use super::requests::{Generator, Request};
use crate::datastructures::span::Span;
use crate::interpreter::Stop;
use crate::passes::const_stages::NotEvaluable;
use crate::utils::diag::Diag;

/// Why a generator produced no code.
#[derive(Debug, Clone)]
pub(super) enum Failure {
    /// it reaches code that compile-time evaluation does not run
    NotEvaluable(NotEvaluable),
    /// it needs something only a run of the program has (its arguments, the clock, an address)
    OnlyAtRunTime(NotEvaluable),
    /// the run stopped: a panic, the step limit, a construct the interpreter does not run
    Stopped(Stop),
    /// it tried input or output (what it tried first)
    Io(&'static str),
}

/// The start of every message: "the generator `derive` of `Parser` failed for `Opts`".
fn headline(generator: &Generator, trait_name: &str, request: &Request) -> String {
    format!("the generator `{}` of `{trait_name}` failed for `{}`", generator.name, request.type_name())
}

/// `d` with the code that prevents the run: where it is, and the calls that reach it.
fn prevented(d: Diag, n: &NotEvaluable) -> Diag {
    let calls = n.chain.iter().map(|f| format!("`{f}`")).collect::<Vec<_>>().join(", which calls ");
    let who = if calls.is_empty() { "it".to_string() } else { format!("it calls {calls}, which") };
    d.label(n.at.0, n.at.1, format!("this {}", n.what)).note(format!("{who} {}", n.what))
}

/// The run of `generator` for `request` failed (`failure` says why); `at` is the generator's declaration.
pub(super) fn failed(request: &Request, generator: &Generator, trait_name: &str, at: Span, failure: &Failure) -> Diag {
    let d = Diag::error(request.module, request.span, headline(generator, trait_name, request))
        .label(generator.module, at, "the generator runs at compile time")
        .note("`@impl(..)` runs the trait's generator while the program is compiled");
    match failure {
        Failure::NotEvaluable(n) => prevented(d, n).hint(
            "a generator runs only code without `extern` functions, `unsafe`, shared storage, tasks and globals \
             computed at run time; build the code without it",
        ),
        Failure::OnlyAtRunTime(n) => prevented(d, n).hint(
            "a generator sees only the declaration it is run for: neither arguments nor the environment, files, the \
             clock, random numbers or addresses; build the code without them",
        ),
        Failure::Stopped(Stop::Limit(msg)) => d
            .note(format!("the generator {msg}"))
            .hint("make sure the generator ends; a generator may run 10 million steps"),
        Failure::Stopped(Stop::Panic(text)) => d
            .note(format!("the generator panicked: {}", panic_message(text)))
            .hint("report errors in the user's code with `meta::error(span, message)` instead of panicking"),
        Failure::Io(what) => d
            .note(format!("the generator tried {what}: generators have no input and output"))
            .hint("return the code instead; report problems with `meta::error(span, message)`"),
        Failure::Stopped(Stop::Exit(status)) => d
            .note(format!("the generator ended the process (exit status {status})"))
            .hint("return the code instead of exiting"),
        Failure::Stopped(stop) => d
            .note(format!("the run stopped: {}", stop.message().trim_start_matches("error: ").trim_end()))
            .hint("build the code with what the interpreter runs"),
    }
}

/// The generator reported `message` at `at` in the user's code with `meta::error`.
pub(super) fn reported(request: &Request, generator: &Generator, trait_name: &str, at: Span, message: &str) -> Diag {
    Diag::error(request.module, at, message.to_string())
        .local_label(request.span, format!("`{}` reports this for `@impl({trait_name})`", generator.name))
        .note(format!("the generator `{}` checks the types it implements `{trait_name}` for", generator.name))
        .hint(format!("change the declaration as the message says, or remove `{trait_name}` from `@impl(..)`"))
}

/// The message of a panic as the runtime writes it (`panic: msg\n  at file:line:col`), without the location.
fn panic_message(text: &str) -> &str {
    let first = text.lines().next().unwrap_or_default();
    first.strip_prefix("panic: ").unwrap_or(first)
}
