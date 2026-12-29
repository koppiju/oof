//! Tests of the language server without threads and streams (`oof::lsp::Session`), as the website runs it: the caller
//! hands over the messages and lets the server work step by step. What the server answers is tested in `lsp.rs`.

use std::time::Duration;

use oof::lsp::Session;
use serde_json::{Value, json};

const MAIN: &str = "file:///session/main.oof";

/// A precondition that only the solver can prove at the call.
const NEEDS_SOLVER: &str = "u32 area(u32 w, u32 h: w * h <= 10000) { w }\n\
                            u32 f(u32 w, u32 h) { if w <= 100 && h <= 100 { area(w, h) } else { 0 } }\n\
                            u8 main() { f(3, 4) as u8 }\n";

/// An initialized session whose diagnostics are due at once, with further settings.
fn session(settings: Value) -> Session {
    let mut session = Session::default();
    let mut options = json!({ "diagnostics": { "delay": 0 } });
    options.as_object_mut().unwrap().extend(settings.as_object().unwrap().clone());
    send(
        &mut session,
        json!({ "id": 0, "method": "initialize", "params": { "capabilities": {}, "initializationOptions": options } }),
    );
    let messages = messages(&mut session);
    assert_eq!(messages[0]["result"]["serverInfo"]["name"], json!("oofc"), "answered at once");
    session
}

fn send(session: &mut Session, message: Value) {
    session.receive(message.to_string().as_bytes()).expect("a message");
}

fn messages(session: &mut Session) -> Vec<Value> {
    let text = String::from_utf8(session.take_messages()).unwrap();
    text.lines().map(|line| serde_json::from_str(line).expect("a message per line")).collect()
}

fn open(session: &mut Session, uri: &str, text: &str) {
    let document = json!({ "uri": uri, "languageId": "oof", "version": 1, "text": text });
    send(session, json!({ "method": "textDocument/didOpen", "params": { "textDocument": document } }));
}

fn change(session: &mut Session, text: &str) {
    let params = json!({ "textDocument": { "uri": MAIN, "version": 2 }, "contentChanges": [{ "text": text }] });
    send(session, json!({ "method": "textDocument/didChange", "params": params }));
}

fn configure(session: &mut Session, settings: Value) {
    let params = json!({ "settings": { "oof": settings } });
    send(session, json!({ "method": "workspace/didChangeConfiguration", "params": params }));
}

/// Lets the session work until nothing is left to do; returns the diagnostics of `main.oof` in the order in which they
/// were published.
fn work(session: &mut Session) -> Vec<Vec<Value>> {
    while let Some(wait) = session.poll().unwrap() {
        assert_eq!(wait, Duration::ZERO, "nothing is due later");
    }
    let published = messages(session).into_iter().filter(|m| m["params"]["uri"] == json!(MAIN));
    published.map(|m| m["params"]["diagnostics"].as_array().unwrap().clone()).collect()
}

/// The last diagnostics that [`work`] publishes.
fn diagnostics(session: &mut Session) -> Vec<Value> {
    work(session).pop().expect("published diagnostics")
}

#[test]
fn a_session_checks_a_program_step_by_step() {
    let mut session = session(json!({}));
    open(
        &mut session,
        MAIN,
        "u8 main() {\n    a := [1, 2, 3]\n    mut i := 0usize\n    while i < 5 { _x := a[i]; i += 1 }\n    0\n}\n",
    );
    assert!(messages(&mut session).is_empty(), "the work waits for `poll`");
    let found = diagnostics(&mut session);
    assert_eq!(found.len(), 1, "{found:#?}");
    assert_eq!(found[0]["severity"], json!(3), "the runtime check");
    assert_eq!(session.poll().unwrap(), None);
    let position = json!({ "line": 3, "character": 24 });
    send(
        &mut session,
        json!({ "id": 7, "method": "textDocument/hover", "params": { "textDocument": { "uri": MAIN }, "position": position } }),
    );
    let answers = messages(&mut session);
    assert_eq!(answers.len(), 1);
    assert!(answers[0]["result"]["contents"]["value"].as_str().unwrap().contains("How to remove it"), "{answers:#?}");
}

#[test]
fn only_the_newest_text_is_checked() {
    let mut session = session(json!({}));
    open(&mut session, MAIN, "u8 main() { true }\n");
    change(&mut session, "u8 main() { x }\n");
    // after the front end of the second text, a third one arrives
    assert_eq!(session.poll().unwrap(), Some(Duration::ZERO));
    change(&mut session, "u8 main() { 0 }\n");
    assert_eq!(work(&mut session), [Vec::<Value>::new()], "published once, for the last text");
}

#[test]
fn a_change_of_another_module_counts() {
    let mut session = session(json!({}));
    open(&mut session, "file:///session/util.oof", "pub u8 answer() { 42 }\n");
    open(&mut session, MAIN, "use .util\n\nu8 main() { util::answer() }\n");
    assert_eq!(diagnostics(&mut session), Vec::<Value>::new());
    let params = json!({ "textDocument": { "uri": "file:///session/util.oof", "version": 2 },
                         "contentChanges": [{ "text": "pub u1 answer() { true }\n" }] });
    send(&mut session, json!({ "method": "textDocument/didChange", "params": params }));
    assert_eq!(diagnostics(&mut session).len(), 1, "the result has another type now");
}

/// Without the solver, what it would decide is neither an error nor proven; the errors that do not depend on it stay.
#[test]
fn what_the_solver_would_decide_is_undecided_until_it_is_available() {
    let mut session = session(json!({ "solverAvailable": false }));
    open(&mut session, MAIN, NEEDS_SOLVER);
    let found = diagnostics(&mut session);
    assert_eq!(found.len(), 1, "{found:#?}");
    assert_eq!((&found[0]["code"], &found[0]["severity"]), (&json!("undecided"), &json!(4)));
    assert_eq!(found[0]["range"]["start"]["line"], json!(1), "at the call");
    let message = found[0]["message"].as_str().unwrap();
    assert!(message.starts_with("not decided yet"), "{message}");

    configure(&mut session, json!({ "solverAvailable": true }));
    assert_eq!(diagnostics(&mut session), Vec::<Value>::new(), "proven");

    configure(&mut session, json!({ "solverAvailable": false }));
    assert_eq!(diagnostics(&mut session)[0]["code"], json!("undecided"), "the answers from before are not used");
    let refuted = NEEDS_SOLVER.replace("f(3, 4)", "area(200, 200)");
    change(&mut session, &refuted);
    let errors = diagnostics(&mut session).into_iter().filter(|d| d["severity"] == json!(1)).count();
    assert_eq!(errors, 1, "refuted without the solver");
}

/// Only the solver proves the bounds check of `xs[n * n - n]`; without it, the check is no finding, and neither is the
/// error of `@nopanic` that rests on it.
#[test]
fn checks_that_the_solver_would_remove_are_undecided() {
    let program = "u32 at([]u32 xs, usize n: xs.len == n * n && n > 0 && n < 1000) { xs[n * n - n] }\n\
                   u8 main() { at(&[0; 4], 2) as u8 }\n";
    for text in [program.to_string(), format!("@nopanic\n{program}")] {
        let mut session = session(json!({}));
        open(&mut session, MAIN, &text);
        assert_eq!(diagnostics(&mut session), Vec::<Value>::new(), "proven with the solver: {text}");
        configure(&mut session, json!({ "solverAvailable": false }));
        let found = diagnostics(&mut session);
        assert!(!found.is_empty() && found.iter().all(|d| d["code"] == json!("undecided")), "{text}{found:#?}");
    }
}

#[test]
fn the_flags_of_the_settings_apply() {
    let mut session = session(json!({}));
    open(&mut session, MAIN, "u8 get([]u8 xs, usize i) { xs[i] }\nu8 main() { get(&[1, 2], 1) }\n");
    assert_eq!(diagnostics(&mut session)[0]["severity"], json!(3), "a runtime check");
    configure(&mut session, json!({ "flags": ["--strict=bounds"] }));
    assert_eq!(diagnostics(&mut session)[0]["severity"], json!(1), "an error in strict mode");
    change(&mut session, "u8 next(u8 x) { x + 1 }\nu8 main() { next(1) }\n");
    configure(&mut session, json!({ "flags": ["--report"] }));
    assert_eq!(diagnostics(&mut session).len(), 1, "the overflow check");
    configure(&mut session, json!({ "flags": ["--report", "--no-arith-report"] }));
    assert_eq!(diagnostics(&mut session), Vec::<Value>::new(), "as in the report of `oofc check`");
}

/// Keywords, attributes and sigils are explained, with links for a client that shows the books.
#[test]
fn the_words_of_the_language_have_hovers() {
    let text = "use std.atomic::{ Atomic }\n\n@nopanic\nu8 id(u8 x) { x }\n\nu8 main() {\n    mut hits := Atomic[u64](0)\n    \
                discard hits.fetch_add(1)\n    sync n := 0\n    lock n as mut v { v += 1 }\n    id(0)\n}\n";
    for has_links in [false, true] {
        let mut session = session(json!({ "referenceLinks": has_links }));
        open(&mut session, MAIN, text);
        for word in ["use", "@nopanic", "mut", ":=", "discard", "sync", "lock"] {
            let before = &text[..text.find(word).unwrap()];
            let character = before.len() - before.rfind('\n').map_or(0, |i| i + 1);
            let position = json!({ "line": before.matches('\n').count(), "character": character });
            let params = json!({ "textDocument": { "uri": MAIN }, "position": position });
            send(&mut session, json!({ "id": 1, "method": "textDocument/hover", "params": params }));
            let answers = messages(&mut session);
            let answer = answers.iter().find(|m| m["id"] == json!(1)).expect("an answer");
            let hover = answer["result"]["contents"]["value"].as_str().unwrap_or_else(|| panic!("`{word}`: {answer}"));
            assert!(hover.starts_with("**`") && hover.contains(word), "`{word}`: {hover}");
            assert_eq!(hover.contains("](oof-docs:language-reference/"), has_links, "`{word}`: {hover}");
        }
    }
}

#[test]
fn what_is_no_message_is_refused() {
    assert!(session(json!({})).receive(b"{").is_err());
}
