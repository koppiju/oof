//! The diagnostics of running generators (D239). Each names the generator and the `@impl(..)` that ran it, says why
//! nothing was generated, and gives a hint.

use super::parts;
use super::requests::{Generator, Request};
use crate::datastructures::span::Span;
use crate::interpreter::Stop;
use crate::passes::const_stages::NotEvaluable;
use crate::passes::parser::ParseError;
use crate::utils::diag::Diag;
use crate::utils::excerpt;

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

/// Why a part of the generated code that came from the user cannot be used.
#[derive(Debug, Clone, PartialEq)]
pub(super) enum BadPart {
    /// `text` is not one name, type or expression: `error`, located in it
    Incomplete { text: String, error: Box<ParseError> },
    /// `text` is empty, or only blanks and comments
    Empty { text: String },
    /// the generator put `text` directly next to code with which it becomes one token
    Joined {
        text: String,
        /// the sign before `text`, if this is what it becomes one token with (`?` before `?i64`)
        sign: Option<String>,
    },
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

/// The code that `generator` returned for `request` contains `unsafe`, which its declaration does not allow. `text` is
/// where the user wrote it if it comes from a text of the user.
pub(super) fn undeclared_unsafe(request: &Request, generator: &Generator, trait_name: &str, text: Option<Span>) -> Diag {
    let name = &generator.name;
    let d = Diag::error(generator.module, generator.declared, format!("the generator `{name}` produces `unsafe` code, but is not declared so"));
    let d = match text {
        Some(at) => d
            .label(request.module, at, "the generator makes this text code")
            .note("a text is data: only the generator decides that it becomes code"),
        None => d,
    };
    d.label(request.module, request.span, format!("the code for this `@impl({trait_name})` contains `unsafe`"))
        .note("whoever writes `@impl(..)` does not see the generated code, so the generator must say that its author vouches for it")
        .hint(format!("write `@implements(unsafe {trait_name})`, or produce code without `unsafe`"))
}

/// The code that `generator` returned for `request`, written in `source`, contains the part `bad` of the user.
pub(super) fn bad_part(request: &Request, generator: &Generator, trait_name: &str, source: &str, bad: &BadPart) -> Diag {
    let uses = |d: Diag| d.local_label(request.span, format!("`{}` uses this code for `@impl({trait_name})`", generator.name));
    let (text, error) = match bad {
        BadPart::Incomplete { text, error } => (text, error),
        BadPart::Empty { text } => {
            let place = parts::place_of(request, source, text, 0);
            let d = Diag::error(request.module, place.unwrap_or(request.span), "this text contains no code");
            return if place.is_some() { uses(d) } else { d }
                .note(format!("the generator `{}` puts it into its own code in the place of a name, a type or an expression", generator.name))
                .hint("write one expression or type");
        }
        BadPart::Joined { text, sign } => {
            let text = excerpt::start(text);
            return Diag::error(request.module, request.span, headline(generator, trait_name, request))
                .note(format!("in the code it returned, `{text}` from your code runs into the code next to it"))
                .hint(match sign {
                    Some(sign) => format!("put the hole in parentheses: `{sign}($t)`"),
                    None => "separate the hole from the code next to it, or make a new name with `meta::ident(f\"opt_{name}\")`".into(),
                });
        }
    };
    let msg = format!("`{}` is not one complete expression or type: {}", excerpt::start(text), error.msg);
    let place = parts::place_of(request, source, text, error.span.lo);
    let d = match place {
        Some(at) => uses(Diag::error(request.module, at, msg)),
        None => Diag::error(request.module, request.span, msg),
    };
    let d = d.note(format!(
        "the generator `{}` puts this code into a place in its own code, which it must not reach out of",
        generator.name
    ));
    let d = error.notes.iter().fold(d, |d, n| d.note(n.clone()));
    d.hint("write one expression or type; several statements are one expression in braces: `{ a; b }`")
}

/// The message of a panic as the runtime writes it (`panic: msg\n  at file:line:col`), without the location.
fn panic_message(text: &str) -> &str {
    let first = text.lines().next().unwrap_or_default();
    first.strip_prefix("panic: ").unwrap_or(first)
}
