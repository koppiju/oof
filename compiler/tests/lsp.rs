//! End-to-end tests of the language server: `oofc lsp` is spawned and driven over stdin/stdout like an editor
//! would.

mod common;

use std::collections::HashMap;
use std::io::{BufRead, BufReader, Read, Write};
use std::path::{Path, PathBuf};
use std::process::{Child, ChildStdin, ChildStdout, Stdio};
use std::sync::mpsc::{self, Receiver};
use std::thread;
use std::time::{Duration, Instant};

use serde_json::{Value, json};

/// How long a test waits for the next message before it fails (instead of hanging when the server stops answering).
const TIMEOUT: Duration = Duration::from_secs(60);

/// A client connected to a running `oofc lsp`. The server is killed when the client is dropped, so a failing test
/// does not leave it running.
struct Client {
    child: Child,
    stdin: ChildStdin,
    /// messages read from the server's output by a reader thread
    messages: Receiver<Value>,
    next_id: u64,
    /// the capabilities of the server (from the response to `initialize`)
    capabilities: Value,
    /// the version of the text given last, by document
    versions: HashMap<String, i32>,
}

impl Drop for Client {
    fn drop(&mut self) {
        let _ = self.child.kill();
        let _ = self.child.wait();
    }
}

/// Reads one framed message; `None` when the server closed its output.
fn read_message(stdout: &mut BufReader<ChildStdout>) -> Option<Value> {
    let mut length = None;
    loop {
        let mut line = String::new();
        if stdout.read_line(&mut line).ok()? == 0 {
            return None;
        }
        let line = line.trim_end();
        if line.is_empty() {
            break;
        }
        if let Some(value) = line.strip_prefix("Content-Length: ") {
            length = Some(value.parse().ok()?);
        }
    }
    let mut body = vec![0; length?];
    stdout.read_exact(&mut body).ok()?;
    serde_json::from_slice(&body).ok()
}

impl Client {
    /// Starts the server and completes the `initialize` handshake.
    fn start() -> Client {
        Client::start_with(Value::Null)
    }

    /// Starts the server and completes the `initialize` handshake, giving the settings `options`.
    fn start_with(options: Value) -> Client {
        Client::start_with_capabilities(options, json!({}))
    }

    /// Starts the server and completes the `initialize` handshake, giving the settings `options` and the client
    /// capabilities `capabilities`.
    fn start_with_capabilities(options: Value, capabilities: Value) -> Client {
        let mut child = common::command(env!("CARGO_BIN_EXE_oofc"))
            .arg("lsp")
            // the server writes the copies of the library sources there, not into the user's cache
            .env("XDG_CACHE_HOME", Path::new(env!("CARGO_TARGET_TMPDIR")).join("lsp-cache"))
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .spawn()
            .expect("failed to start the language server");
        let stdin = child.stdin.take().unwrap();
        let mut stdout = BufReader::new(child.stdout.take().unwrap());
        let (sender, messages) = mpsc::channel();
        thread::spawn(move || {
            while let Some(message) = read_message(&mut stdout) {
                if sender.send(message).is_err() {
                    break;
                }
            }
        });
        let mut client =
            Client { child, stdin, messages, next_id: 0, capabilities: Value::Null, versions: HashMap::new() };
        let result = client.request("initialize", json!({ "capabilities": capabilities, "initializationOptions": options }));
        client.capabilities = result["capabilities"].clone();
        assert_eq!(result["capabilities"]["textDocumentSync"]["change"], json!(1), "full synchronization");
        assert_eq!(result["serverInfo"]["name"], json!("oofc"));
        client.notify("initialized", json!({}));
        client
    }

    fn send(&mut self, message: Value) {
        let body = message.to_string();
        write!(self.stdin, "Content-Length: {}\r\n\r\n{body}", body.len()).unwrap();
        self.stdin.flush().unwrap();
    }

    /// The next message of the server; fails the test if none arrives within [`TIMEOUT`].
    fn receive(&mut self) -> Value {
        self.messages.recv_timeout(TIMEOUT).expect("no message from the server (closed or timed out)")
    }

    /// Sends a request and returns the result of its response (skipping notifications sent meanwhile).
    fn request(&mut self, method: &str, params: Value) -> Value {
        let response = self.response(method, params);
        assert!(response.get("error").is_none(), "{response}");
        response["result"].clone()
    }

    /// Sends a request that fails and returns the message of the error.
    fn request_error(&mut self, method: &str, params: Value) -> String {
        let response = self.response(method, params);
        assert_eq!(response["error"]["code"], json!(-32803), "{response}");
        response["error"]["message"].as_str().unwrap().to_string()
    }

    /// Sends a request and returns its response (skipping notifications sent meanwhile).
    fn response(&mut self, method: &str, params: Value) -> Value {
        self.next_id += 1;
        let id = self.next_id;
        self.send(json!({ "jsonrpc": "2.0", "id": id, "method": method, "params": params }));
        loop {
            let message = self.receive();
            if message["id"] == json!(id) {
                return message;
            }
        }
    }

    fn notify(&mut self, method: &str, params: Value) {
        self.send(json!({ "jsonrpc": "2.0", "method": method, "params": params }));
    }

    fn open(&mut self, uri: &str, text: &str) {
        let doc = json!({ "uri": uri, "languageId": "oof", "version": 1, "text": text });
        self.versions.insert(uri.to_string(), 1);
        self.notify("textDocument/didOpen", json!({ "textDocument": doc }));
    }

    fn change(&mut self, uri: &str, version: i32, text: &str) {
        let doc = json!({ "uri": uri, "version": version });
        self.versions.insert(uri.to_string(), version);
        self.notify("textDocument/didChange", json!({ "textDocument": doc, "contentChanges": [{ "text": text }] }));
    }

    fn close(&mut self, uri: &str) {
        self.versions.remove(uri);
        self.notify("textDocument/didClose", json!({ "textDocument": { "uri": uri } }));
    }

    /// The diagnostics of the next `publishDiagnostics` notification for the present text of `uri` (one for an older
    /// text may still arrive after a change).
    fn diagnostics(&mut self, uri: &str) -> Vec<Value> {
        let version = json!(self.versions.get(uri));
        loop {
            let message = self.receive();
            let params = &message["params"];
            if message["method"] == json!("textDocument/publishDiagnostics")
                && params["uri"] == json!(uri)
                && params["version"] == version
            {
                return params["diagnostics"].as_array().unwrap().clone();
            }
        }
    }

    /// Shuts the server down and checks that it exits successfully.
    fn shutdown(mut self) {
        assert_eq!(self.request("shutdown", Value::Null), Value::Null);
        self.notify("exit", Value::Null);
        assert!(self.child.wait().unwrap().success());
    }
}

/// A fresh directory for the files of one test (the documents need not exist on disk).
fn workspace(name: &str) -> PathBuf {
    let dir = common::target_tmp().join("lsp").join(name);
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    dir
}

fn uri(path: &Path) -> String {
    format!("file://{}", path.display())
}

#[test]
fn type_errors_are_published_and_cleared_when_fixed() {
    let main = uri(&workspace("type_error").join("main.oof"));
    let mut client = Client::start();
    client.open(&main, "u8 main() {\n    true\n}\n");
    let diagnostics = client.diagnostics(&main);
    assert_eq!(diagnostics.len(), 1, "{diagnostics:#?}");
    let d = &diagnostics[0];
    assert_eq!(d["severity"], json!(1), "error");
    assert_eq!(d["source"], json!("oof"));
    assert_eq!(d["range"]["start"], json!({ "line": 1, "character": 4 }), "{d}");
    client.change(&main, 2, "u8 main() {\n    0\n}\n");
    assert_eq!(client.diagnostics(&main), Vec::<Value>::new());
    client.shutdown();
}

/// Warnings arrive as warnings (severity 2), with their secondary locations and their fix as a quick fix.
#[test]
fn warnings_are_published_with_their_locations_and_fixes() {
    let main = uri(&workspace("warnings").join("main.oof"));
    let mut client = Client::start();
    client.open(&main, "u8 main() {\n    mut u32 x = 1\n    x = 2\n    0\n}\n");
    let diagnostics = client.diagnostics(&main);
    assert_eq!(diagnostics.len(), 1, "{diagnostics:#?}");
    let d = &diagnostics[0];
    assert_eq!(d["severity"], json!(2), "warning");
    assert!(d["message"].as_str().unwrap().starts_with("the variable `x` is assigned but never read"), "{d}");
    assert_eq!(d["range"]["start"], json!({ "line": 1, "character": 12 }), "{d}");
    let related: Vec<u64> = d["relatedInformation"]
        .as_array()
        .unwrap()
        .iter()
        .map(|r| r["location"]["range"]["start"]["line"].as_u64().unwrap())
        .collect();
    assert_eq!(related, vec![2, 1], "the assignment and the declaration");
    let range = json!({ "start": { "line": 1, "character": 12 }, "end": { "line": 1, "character": 12 } });
    let params = json!({ "textDocument": { "uri": main }, "range": range, "context": { "diagnostics": [] } });
    let actions = client.request("textDocument/codeAction", params);
    assert!(actions[0]["title"].as_str().unwrap().contains("`_x`"), "{actions:#}");
    client.shutdown();
}

/// D242: a bounds check that a precondition on a parameter would prove offers that precondition as a quick fix,
/// which inserts it after the parameter; with it, the check is gone.
#[test]
fn missing_preconditions_are_quick_fixes() {
    let main = uri(&workspace("precondition_fix").join("main.oof"));
    let mut client = Client::start();
    let text = "struct Player([char] name, u32 score)\n&Player best([]Player players) {\n    mut usize top = 0\n    \
                for i in 1..players.len {\n        if players[i].score > players[top].score { top = i }\n    }\n    \
                &players[top]\n}\nu8 main() {\n    mut players := new [Player]\n    players.push(Player(\"ada\", 12))\n    \
                p := best(&players)\n    io::println(f\"{p.name}\")\n    0\n}\nuse std.io\n";
    client.open(&main, text);
    let diagnostics = client.diagnostics(&main);
    assert_eq!(diagnostics.len(), 1, "{diagnostics:#?}");
    let at = position(text, "players[top]", 1);
    let params = json!({ "textDocument": { "uri": main }, "range": { "start": at, "end": at }, "context": { "diagnostics": [] } });
    let actions = client.request("textDocument/codeAction", params);
    assert_eq!(actions[0]["title"], json!("Add the precondition `players.len > 0`"), "{actions:#}");
    let edit = &actions[0]["edit"]["changes"][&main][0];
    assert_eq!(edit["newText"], json!(": players.len > 0"));
    assert_eq!(edit["range"]["start"], json!({ "line": 1, "character": 29 }));
    let fixed = text.replace("[]Player players)", "[]Player players: players.len > 0)");
    client.change(&main, 2, &fixed);
    assert_eq!(client.diagnostics(&main), Vec::<Value>::new());
    client.shutdown();
}

#[test]
fn remaining_runtime_checks_are_reported() {
    let main = uri(&workspace("runtime_check").join("main.oof"));
    let mut client = Client::start();
    let text =
        "u8 main() {\n    a := [1, 2, 3]\n    mut i := 0usize\n    while i < 5 { _x := a[i]; i += 1 }\n    0\n}\n";
    client.open(&main, text);
    let diagnostics = client.diagnostics(&main);
    assert_eq!(diagnostics.len(), 1, "{diagnostics:#?}");
    let d = &diagnostics[0];
    assert_eq!(d["severity"], json!(3), "information");
    assert_eq!(d["source"], json!("oof-hbc"));
    assert_eq!(d["range"]["start"], json!({ "line": 3, "character": 24 }), "{d}");
    let message = d["message"].as_str().unwrap();
    let headline = "runtime check B0001 in `main`: index into `a`, and the compiler cannot prove that the index is \
                    smaller than the length";
    // only the headline: the hover shows the details, and editors show the message in the hover too
    assert_eq!(message, headline);
    let hover = client.hover(&main, text, "a[i]", 0).unwrap();
    assert!(!hover.contains("runtime check B0001"), "the headline is not repeated: {hover}");
    assert!(hover.contains("- What is checked: before the element is accessed"), "{hover}");
    assert!(hover.contains("- Why it can't be proven: the index is computed at run time"), "{hover}");
    assert!(hover.contains("- How to remove it: iterate with `for x in a`"), "{hover}");
    client.shutdown();
}

/// The message of the only diagnostic of `text`, checked to be a note of a remaining runtime check (shown as
/// information) that marks exactly `needle` (for an operation: the operation, not the assignment it is part of).
fn only_note(client: &mut Client, main: &str, text: &str, needle: &str) -> String {
    let diagnostics = client.diagnostics(main);
    assert_eq!(diagnostics.len(), 1, "{diagnostics:#?}");
    let d = &diagnostics[0];
    assert_eq!((&d["severity"], &d["code"], &d["source"]), (&json!(3), &Value::Null, &json!("oof-hbc")), "{d}");
    assert_eq!(d["range"], range_of(text, needle, 0), "{d}");
    d["message"].as_str().unwrap().to_string()
}

/// The check of an `assume` may panic like any other runtime check: the editor marks it, although the report lists
/// it only with `--report=all` (D157).
#[test]
fn assumed_conditions_are_marked_as_runtime_checks() {
    let main = uri(&workspace("assumed_check").join("main.oof"));
    let mut client = Client::start();
    let text = "pub f32 div(f32 a: a != 0, f32 b: b != 0) assume div != 0 {\n    a / b\n}\nu8 main() { 0 }\n";
    client.open(&main, text);
    let message = only_note(&mut client, &main, text, "div != 0");
    assert_eq!(message, "runtime check S0001 in `div`: the program assumes `div != 0`, and checks it at run time");
    client.shutdown();
}

/// An integer operation whose overflow is not proven gets a note with the hover of a remaining runtime check; with
/// a test that bounds its operands, it has none.
#[test]
fn unproven_overflow_checks_are_reported() {
    let main = uri(&workspace("overflow_note").join("main.oof"));
    let mut client = Client::start();
    let text = "u32 sum([]u32 a) {\n    mut u32 s = 0\n    for x in a { s = s + x }\n    s\n}\n\
                u8 main() {\n    xs := [1, 2] as [u32]\n    _x := sum(xs[..])\n    0\n}\n";
    client.open(&main, text);
    let message = only_note(&mut client, &main, text, "s + x");
    let headline = "runtime check V0001 in `sum`: `s + x` may overflow, and the compiler cannot prove that the result fits in \
                    `u32`";
    assert_eq!(message, headline);
    let hover = client.hover(&main, text, "s + x", 0).unwrap();
    assert!(hover.contains("- What is checked: the program checks at run time that the result of `s + x` fits"), "{hover}");
    assert!(hover.contains("- Why it can't be proven: the compiler follows the ranges"), "{hover}");
    assert!(hover.contains("compute in a wider type (`a as u64 + b as u64`)"), "{hover}");
    assert!(hover.contains("the wrapping `+%` or the saturating `+|`"), "{hover}");
    let guarded = text.replace("s = s + x }", "if s <= 1000 && x <= 1000 { s = s + x } }");
    client.change(&main, 2, &guarded);
    assert_eq!(client.diagnostics(&main), Vec::<Value>::new());
    client.shutdown();
}

/// Every arithmetic check has a note of its own, which marks its operation and explains no other check: each operation
/// of a nested expression separately, and a compound assignment as a whole (it is the operation).
#[test]
fn arithmetic_checks_mark_their_operation() {
    let main = uri(&workspace("operation_ranges").join("main.oof"));
    let mut client = Client::start();
    let text = "u32 f(u32 a, u32 b, u32 c) {\n    mut u32 s = 0\n    s = a * b + c\n    s += c\n    s\n}\n\
                u8 main() {\n    _x := f(1, 2, 3)\n    0\n}\n";
    client.open(&main, text);
    let diagnostics = client.diagnostics(&main);
    let operations = ["a * b", "a * b + c", "s += c"];
    assert_eq!(diagnostics.len(), operations.len(), "{diagnostics:#?}");
    for operation in operations {
        let range = range_of(text, operation, 0);
        let note = diagnostics.iter().find(|d| d["range"] == range).unwrap_or_else(|| panic!("no note: {operation}"));
        let message = note["message"].as_str().unwrap();
        assert!(message.contains(&format!("in `f`: `{operation}` may overflow")), "{message}");
        assert!(!message.contains("--report=all") && !message.contains("arithmetic check V"), "{message}");
        assert!(note.get("relatedInformation").is_none_or(|r| r.as_array().unwrap().is_empty()), "{note:#}");
    }
    client.shutdown();
}

/// The first example of the page "Structs" of the language reference: both additions are marked, each with an
/// explanation of its own check only.
#[test]
fn both_additions_of_the_struct_example_have_a_note() {
    let page = include_str!("../../docs/language-reference/src/items/structs.md");
    let text = page.split("```oof\n").nth(1).and_then(|rest| rest.split("```").next()).unwrap();
    let main = uri(&workspace("struct_example").join("main.oof"));
    let mut client = Client::start();
    client.open(&main, text);
    let notes = client.diagnostics(&main);
    let operations = [("this.position.x += dx", "position.y"), ("this.position.y += dy", "position.x")];
    assert_eq!(notes.len(), operations.len(), "{notes:#?}");
    for (note, (operation, other)) in notes.iter().zip(operations) {
        assert_eq!(note["range"], range_of(text, operation, 0));
        let hover = client.hover(&main, text, operation, 0).unwrap_or_default();
        for card in [note.to_string(), hover] {
            assert!(card.contains(operation), "{card}");
            assert!(!card.contains(other) && !card.contains("--report=all"), "{card}");
        }
    }
    client.shutdown();
}

/// The other kinds of checks are not grouped either: every index, division and slice has a note, and so has every call
/// of a library function with a check inside.
#[test]
fn every_check_of_a_function_has_a_note() {
    let main = uri(&workspace("notes_per_check").join("main.oof"));
    let text = "u64 f([]u64 xs, usize i, usize j, u64 a, u64 b) {\n    s := xs[i..]\n    t := xs[j..]\n    \
                x := xs[i]\n    y := xs[j]\n    p := a / b\n    q := b / a\n    discard (x, y, p, q, s, t)\n    \
                discard (0u64..=a).len()\n    discard (0u64..=b).len()\n    0\n}\n\
                u8 main() {\n    discard f(&[1, 2], 0, 1, 1, 1)\n    0\n}\n";
    let mut client = Client::start();
    client.open(&main, text);
    let ranges: Vec<Value> = client.diagnostics(&main).iter().map(|d| d["range"].clone()).collect();
    let operations =
        ["xs[i]", "xs[j]", "a / b", "b / a", "xs[i..]", "xs[j..]", "(0u64..=a).len()", "(0u64..=b).len()"];
    for operation in operations {
        assert!(ranges.contains(&range_of(text, operation, 0)), "no note at {operation}: {ranges:#?}");
    }
    assert_eq!(ranges.len(), operations.len(), "{ranges:#?}");
    client.shutdown();
}

/// Two checks of each kind that is not about numbers: preconditions, lifetimes and accesses.
const TWO_CHECKS_PER_KIND: &str = r#"use std.process

struct Node(u32 v, ?*Node next)
@affine
struct P(i32 x)
enum Slot(Full(P v), Empty)

u32 half(u32 n: n % 2 == 0) { n / 2 }

u32 halves(u32 a, u32 b) { half(a) ^ half(b) }

u32 cut(&mut Node a, &mut Node b, &Node kept) {
    a.next = none
    b.next = none
    kept.v
}

u0 clear(&mut Slot a, &mut Slot b) {
    *a = Slot::Empty
    *b = Slot::Empty
}

i32 visit(&mut Slot s, &mut Slot t, &mut Slot u) {
    match s {
        Full(p) => { clear(t, u); p.x }
        Empty => 0
    }
}

u8 main() {
    n := process::args().len
    mut a := Node(1, new Node(2, none))
    mut b := Node(1, new Node(3, none))
    if n == 5 {
        if some(kept) = &a.next { discard cut(&mut a, &mut b, kept) }
    } else if n == 6 {
        if some(kept) = &b.next { discard cut(&mut a, &mut b, kept) }
    }
    mut s := Slot::Full(P(1))
    mut t := Slot::Full(P(1))
    if n == 5 { discard visit(&mut s, &mut s, &mut t) }
    if n == 6 { discard visit(&mut s, &mut t, &mut s) }
    discard halves(n as u32, n as u32)
    0
}
"#;

/// Two checks of a kind in one function are two notes, each at its own operation and about it alone.
#[test]
fn preconditions_lifetimes_and_accesses_have_a_note_per_check() {
    let main = uri(&workspace("notes_per_kind").join("main.oof"));
    let text = TWO_CHECKS_PER_KIND;
    let mut client = Client::start();
    client.open(&main, text);
    let notes = client.diagnostics(&main);
    let pairs = [
        ("half(a)", "half(b)", ["`a % 2 == 0`", "`b % 2 == 0`"]),
        ("a.next = none", "b.next = none", ["`a.next`", "`b.next`"]),
        ("*a = Slot::Empty", "*b = Slot::Empty", ["`*a`", "`*b`"]),
    ];
    for (first, second, [of_first, of_second]) in pairs {
        for (operation, own, other) in [(first, of_first, of_second), (second, of_second, of_first)] {
            let range = range_of(text, operation, 0);
            let here: Vec<&Value> = notes.iter().filter(|d| d["range"] == range).collect();
            let [note] = here[..] else { panic!("{} notes at {operation}: {notes:#?}", here.len()) };
            let message = note["message"].as_str().unwrap();
            assert!(message.contains(own) && !message.contains(other), "{operation}: {message}");
        }
    }
    client.shutdown();
}

/// An operation in a loop has one note, although the loop is compiled in two versions that both contain it (the report
/// lists both checks).
#[test]
fn an_operation_in_a_loop_has_one_note() {
    let main = uri(&workspace("operation_in_loop").join("main.oof"));
    let text = "u64 total(u64 n) {\n    mut u64 sum = 0\n    for i in 0..n { sum += i * i }\n    sum\n}\n\
                u8 main() {\n    discard total(3)\n    0\n}\n";
    let mut client = Client::start();
    client.open(&main, text);
    let ranges: Vec<Value> = client.diagnostics(&main).iter().map(|d| d["range"].clone()).collect();
    assert_eq!(ranges, [range_of(text, "sum += i * i", 0), range_of(text, "i * i", 0)]);
    client.shutdown();
}

/// A division by a divisor that may be 0 gets a hint whose quick fix adds the precondition that proves it (D242).
#[test]
fn unproven_divisions_are_reported_with_their_precondition() {
    let main = uri(&workspace("division_note").join("main.oof"));
    let mut client = Client::start();
    let text = "u32 ratio(u32 a, u32 b) {\n    a / b\n}\nu8 main() {\n    _x := ratio(6, 2)\n    0\n}\n";
    client.open(&main, text);
    let message = only_note(&mut client, &main, text, "a / b");
    assert!(message.starts_with("runtime check Z0001 in `ratio`: `a / b` divides by a value that may be 0"), "{message}");
    let hover = client.hover(&main, text, "a / b", 0).unwrap();
    assert!(hover.contains("the divisor is not 0"), "{hover}");
    assert!(hover.contains("excludes 0 for the parameter `b`"), "{hover}");
    assert!(hover.contains("- How to remove it: add the precondition `b != 0`"), "{hover}");
    let at = position(text, "a / b", 0);
    let params = json!({ "textDocument": { "uri": main }, "range": { "start": at, "end": at }, "context": { "diagnostics": [] } });
    let actions = client.request("textDocument/codeAction", params);
    assert_eq!(actions[0]["title"], json!("Add the precondition `b != 0`"), "{actions:#}");
    client.shutdown();
}

/// A slice whose bounds are not proven gets a note; an index check stays a single note of the instrumentation
/// report, with no second note for the same operation.
#[test]
fn unproven_slices_are_reported_and_index_checks_not_duplicated() {
    let main = uri(&workspace("slice_note").join("main.oof"));
    let mut client = Client::start();
    let text = "u32 first([]u32 a, usize lo, usize hi) {\n    s := a[lo..hi]\n    s.len as u32\n}\n\
                u8 main() {\n    _x := first(&[1, 2, 3], 0, 2)\n    0\n}\n";
    client.open(&main, text);
    let message = only_note(&mut client, &main, text, "a[lo..hi]");
    assert!(message.starts_with("runtime check in `first`: slice of `a`, and the compiler cannot prove"), "{message}");
    let hover = client.hover(&main, text, "a[lo..hi]", 0).unwrap();
    assert!(hover.contains("`if lo <= hi && hi <= a.len`"), "{hover}");
    let indexed = "u32 at([]u32 a, usize i) {\n    a[i]\n}\nu8 main() {\n    _x := at(&[1, 2, 3], 0)\n    0\n}\n";
    client.change(&main, 2, indexed);
    let message = only_note(&mut client, &main, indexed, "a[i]");
    assert!(message.starts_with("runtime check B0001 in `at`"), "{message}");
    client.shutdown();
}

/// An `unreachable` the compiler cannot prove gets an information note with the advice of its check `N`; once a
/// test rules its path out, the note disappears.
#[test]
fn unproven_unreachable_is_reported() {
    let main = uri(&workspace("unreachable_note").join("main.oof"));
    let mut client = Client::start();
    let text = "i32 sign(i32 x) {\n    if x > 0 { return 1 }\n    if x < 0 { return -1 }\n    if x != 0 { unreachable(\"x is 0\") }\n    0\n}\n\
                u8 main() {\n    _x := sign(2)\n    0\n}\n";
    client.open(&main, text);
    let note = "unreachable(\"x is 0\")";
    // the forward ranges keep `x` in `0..=0` after both returns: the claim is proven, nothing is reported
    assert_eq!(client.diagnostics(&main), Vec::<Value>::new());
    let unproven = text.replace("if x < 0 { return -1 }\n", "");
    client.change(&main, 2, &unproven);
    let message = only_note(&mut client, &main, &unproven, note);
    let headline = "runtime check N0001 in `sign`: reaching `unreachable(\"x is 0\")`, and the compiler cannot prove \
                    that this point is never reached";
    assert_eq!(message, headline);
    let hover = client.hover(&main, &unproven, note, 0).unwrap();
    assert!(hover.contains("- How to remove it: let the compiler see why the point cannot be reached"), "{hover}");
    client.shutdown();
}

/// A loop that is not proven to end gets the termination advice as an information note (D-2026-12-13b), with why
/// and how in its hover; `@diverges` says that the function may run forever: the note moves to the call.
#[test]
fn unproven_loops_get_the_termination_advice() {
    let main = uri(&workspace("termination_advice").join("main.oof"));
    let mut client = Client::start();
    let text = "u32 steps(u32 x) {\n    mut y := x\n    mut n := 0 as u32\n    \
                while y > 1 { y = if y % 2 == 0 { y / 2 } else { 3 *% y +% 1 }; n +%= 1 }\n    n\n}\n\
                u8 main() {\n    _x := steps(27)\n    0\n}\n";
    client.open(&main, text);
    let diagnostics = client.diagnostics(&main);
    assert_eq!(diagnostics.len(), 1, "{diagnostics:#?}");
    let d = &diagnostics[0];
    assert_eq!(d["severity"], json!(3), "information");
    assert_eq!(d["range"], range_of(text, "while y > 1", 0), "only the head of the loop is marked");
    let message = d["message"].as_str().unwrap();
    assert!(message.contains("this loop is not proven to end"), "{message}");
    let hover = client.hover(&main, text, "while", 0).unwrap();
    assert!(hover.contains("declare `steps` `@diverges` if it may run forever"), "{hover}");
    // the function may run forever on purpose: its caller is told at the call, once
    let diverging = format!("@diverges\n{text}");
    client.change(&main, 2, &diverging);
    let diagnostics = client.diagnostics(&main);
    assert_eq!(diagnostics.len(), 1, "{diagnostics:#?}");
    assert_eq!(diagnostics[0]["message"], json!("this calls `steps`, which may run forever"));
    assert_eq!(diagnostics[0]["range"], range_of(&diverging, "steps(27)", 0));
    client.shutdown();
}

/// The advice on a loop marks its head only, whatever the kind of loop; also as an error of a `@halts` function.
#[test]
fn the_termination_advice_marks_the_heads_of_loops() {
    let main = uri(&workspace("loop_heads").join("main.oof"));
    let mut client = Client::start();
    let text = r#"struct Ones(u32 step)
impl Iterator[u32] for Ones {
    ?u32 mut.next() { some(this.step) }
}

u32 sum() {
    mut n := 0u32
    for x in Ones(1) {
        n +%= x
    }
    n
}

u32 first(u32 from) {
    mut n := from
    loop {
        n +%= 2
        if n == 7 { return n }
    }
}

@allow(unchanged_condition)
u32 repeat(&mut [?u32; 1] v) {
    mut n := 0u32
    while some(x) = v[0] {
        n +%= x
    }
    n
}

u32 nested(u32 from) {
    mut u32 a = from
    while a != 7 {
        mut u32 b = a
        while b != 9 { b +%= 2 }
        a = b *% 3
    }
    a
}

u8 main() {
    _a := sum()
    _b := first(1)
    _d := nested(2)
    mut v := [some(1u32)]
    _c := repeat(&mut v)
    0
}
"#;
    client.open(&main, text);
    let marked = |client: &mut Client, text: &str, heads: &[&str]| {
        let diagnostics = client.diagnostics(&main);
        let loops: Vec<_> = diagnostics.iter().filter(|d| d["message"].as_str().unwrap().contains("this loop")).collect();
        let ranges: Vec<_> = loops.iter().map(|d| d["range"].clone()).collect();
        let expected: Vec<_> = heads.iter().map(|head| range_of(text, head, 0)).collect();
        assert_eq!(ranges, expected, "{diagnostics:#?}");
    };
    let heads = ["for x in Ones(1)", "loop", "while some(x) = v[0]", "while a != 7", "while b != 9"];
    marked(&mut client, text, &heads);
    let promised = text.replace("u32 sum()", "@halts\nu32 sum()");
    client.change(&main, 2, &promised);
    // (beside an error there is no advice)
    marked(&mut client, &promised, &heads[..1]);
    client.shutdown();
}

/// An error exit that gives values up by their error-path destructors gets an inlay hint after it and a hover
/// section naming the destructors.
#[test]
fn error_exits_show_what_their_error_path_destructors_give_up() {
    let main = uri(&workspace("error_releases").join("main.oof"));
    let mut client = Client::start();
    let text = "@copy enum E(BAD)\n@linear\nstruct Res(i32 id)\nimpl Res {\n    u0 close(Self r) !E { _, .. := r }\n    \
                @implicit(on_error) u0 drop(Self self) { _, .. := self }\n}\nu0 may_fail() !E { oof::BAD }\n\
                u0 work() !E {\n    r := Res(1)\n    may_fail()!\n    r->close()!\n}\nu8 main() { work() catch {}; 0 }\n";
    client.open(&main, text);
    assert_eq!(client.diagnostics(&main), Vec::<Value>::new());
    let range = json!({ "start": { "line": 0, "character": 0 }, "end": { "line": 14, "character": 0 } });
    let hints = client.request("textDocument/inlayHint", json!({ "textDocument": { "uri": main }, "range": range }));
    let hints = hints.as_array().expect("inlay hints");
    assert_eq!(hints.len(), 1, "{hints:#?}");
    assert_eq!(hints[0]["position"], json!({ "line": 10, "character": 15 }), "after `may_fail()!`");
    assert_eq!(hints[0]["label"], json!("on error: r->drop()"));
    assert!(hints[0]["tooltip"].as_str().unwrap().contains("- `r` by `r->drop()` (`Res::drop`)"), "{hints:#?}");
    let hover = client.hover(&main, text, "may_fail()!", 0).unwrap();
    assert!(hover.contains("**error exit**") && hover.contains("`Res::drop`"), "{hover}");
    client.shutdown();
}

/// D226: the hint names the method that gives the value up, also when it is not the destructor.
#[test]
fn error_exit_hints_name_the_release_method() {
    let main = uri(&workspace("error_release_methods").join("main.oof"));
    let mut client = Client::start();
    let text = "@copy enum E(BAD)\n@linear\nstruct Tx(i32 id)\nimpl Tx {\n    u0 commit(Self t) !E { _, .. := t }\n    \
                @implicit(on_error) u0 abort(Self self) { _, .. := self }\n}\nu0 may_fail() !E { oof::BAD }\n\
                u0 work() !E {\n    stream := Tx(1)\n    may_fail()!\n    stream->commit()!\n}\n\
                u8 main() { work() catch {}; 0 }\n";
    client.open(&main, text);
    assert_eq!(client.diagnostics(&main), Vec::<Value>::new());
    let hints = client.inlay_hints(&main, 14);
    assert_eq!(hints.len(), 1, "{hints:#?}");
    assert_eq!(hints[0]["label"], json!("on error: stream->abort()"));
    assert!(hints[0]["tooltip"].as_str().unwrap().contains("`Tx::abort`"), "{hints:#?}");
    let hover = client.hover(&main, text, "may_fail()!", 0).unwrap();
    assert!(hover.contains("- `stream` by `stream->abort()` (`Tx::abort`)"), "{hover}");
    client.shutdown();
}

impl Client {
    /// The inlay hints of `uri` in its first `lines` lines.
    fn inlay_hints(&mut self, uri: &str, lines: u32) -> Vec<Value> {
        let range = json!({ "start": { "line": 0, "character": 0 }, "end": { "line": lines, "character": 0 } });
        let hints = self.request("textDocument/inlayHint", json!({ "textDocument": { "uri": uri }, "range": range }));
        hints.as_array().expect("inlay hints").clone()
    }
}

const CELSIUS: &str = "@copy struct Celsius(f64 deg)\nimpl Celsius {\n    @implicit pub Self init(f64 d) { Self(d) }\n}\n\
                       u8 main() {\n    Celsius _c = 21.5\n    _x := 2.0\n    0\n}\n";

/// Hovering a value converted by an `@implicit` constructor, or the name or `=` of the declaration it initializes,
/// names the constructor with a link to it; the call is no inlay hint unless the client enables
/// `oof.inlayHints.implicitConversions` (D224).
#[test]
fn implicit_constructor_calls_show_on_hover() {
    let main = uri(&workspace("implicit_init").join("main.oof"));
    let mut client = Client::start_with(json!({ "inlayHints": { "types": false } }));
    client.open(&main, CELSIUS);
    assert_eq!(client.diagnostics(&main), Vec::<Value>::new());
    assert_eq!(client.inlay_hints(&main, 9), Vec::<Value>::new(), "no conversion hints by default");
    for (needle, what) in [("21.5", "the value"), ("_c", "the declared name"), ("= 21", "the `=`")] {
        let hover = client.hover(&main, CELSIUS, needle, 0).unwrap_or_default();
        assert!(hover.contains("converted to `Celsius` by [`@implicit init(f64)`]("), "{what}: {hover}");
        assert!(hover.contains("main.oof#L3,24) of `Celsius`"), "{what}: link to the constructor: {hover}");
    }
    let hover = client.hover(&main, CELSIUS, "2.0", 0).unwrap_or_default();
    assert!(!hover.contains("implicit conversion"), "{hover}");
    client.shutdown();
}

/// The type arguments that a collection declared without them takes from a collecting `for` show on hover (D224).
#[test]
fn hover_shows_type_arguments_inferred_from_a_for() {
    let main = uri(&workspace("implicit_init_for").join("main.oof"));
    let mut client = Client::start();
    let text = "use std.collections::Map\nu8 main() {\n    Map m = for i in 0..10usize { (i, f\"{i}\") }\n    \
                m.len() as u8\n}\n";
    client.open(&main, text);
    assert_eq!(client.diagnostics(&main), Vec::<Value>::new());
    let hover = client.hover(&main, text, "m =", 0).unwrap_or_default();
    assert!(hover.contains("Map[usize, [char]] m"), "{hover}");
    assert!(hover.contains("converted to `Map[usize, [char]]` by [`@implicit init([(K, V)])`]("), "{hover}");
    client.shutdown();
}

/// With `oof.inlayHints.implicitConversions` (initialization option or configuration change), a converted value
/// gets inlay hints that spell out the hidden call around it (`Celsius(` and `)`).
#[test]
fn implicit_constructor_calls_show_as_inlay_hints_if_enabled() {
    let main = uri(&workspace("implicit_init_hints").join("main.oof"));
    let options = json!({ "inlayHints": { "implicitConversions": true, "types": false } });
    let mut client = Client::start_with(options);
    client.open(&main, CELSIUS);
    assert_eq!(client.diagnostics(&main), Vec::<Value>::new());
    let hints = client.inlay_hints(&main, 9);
    assert_eq!(hints.len(), 2, "only the converted value: {hints:#?}");
    assert_eq!(hints[0]["position"], json!({ "line": 5, "character": 17 }), "before `21.5`");
    assert_eq!(hints[0]["label"], json!("Celsius("));
    assert_eq!(hints[1]["position"], json!({ "line": 5, "character": 21 }), "after `21.5`");
    assert_eq!(hints[1]["label"], json!(")"));
    assert!(hints[0]["tooltip"].as_str().unwrap().contains("converted to `Celsius`"), "{hints:#?}");
    let off = json!({ "settings": { "oof": { "inlayHints": { "implicitConversions": false } } } });
    client.notify("workspace/didChangeConfiguration", off);
    assert_eq!(client.inlay_hints(&main, 9), Vec::<Value>::new(), "switched off");
    client.shutdown();
}

/// The label, position and inserted text of a type hint.
fn type_hint(hint: &Value) -> (String, (u64, u64), Option<String>) {
    let position = (hint["position"]["line"].as_u64().unwrap(), hint["position"]["character"].as_u64().unwrap());
    let edit = hint["textEdits"].as_array().map(|edits| {
        assert_eq!(edits.len(), 1, "{hint}");
        assert_eq!(edits[0]["range"]["start"], hint["position"], "inserted at the hint: {hint}");
        assert_eq!(edits[0]["range"]["end"], hint["position"], "nothing replaced: {hint}");
        edits[0]["newText"].as_str().unwrap().to_string()
    });
    (hint["label"].as_str().unwrap().to_string(), position, edit)
}

/// A variable declared without a type shows the inferred type before its name (`i32 x := 32`), and clicking the
/// hint writes the type there; unpacked variables get a hint each that cannot be clicked, and there is none where
/// the initializer names the type.
#[test]
fn inferred_types_show_before_the_names() {
    let main = uri(&workspace("type_hints").join("main.oof"));
    let mut client = Client::start();
    let text = "struct Point(i32 x, i32 y)\nu8 main() {\n    x := 32\n    mut y := 2.5\n    p := Point(1, 2)\n    \
                a, b := (1u8, true)\n    for i in 0..3 { if i > 1 { y += 1.0 } }\n    \
                fn i32 (i32) twice = (n) => n *% 2\n    \
                (x +% p.x +% twice(a as i32) +% b as i32) as u8\n}\n";
    client.open(&main, text);
    assert_eq!(client.diagnostics(&main), Vec::<Value>::new());
    let hints: Vec<_> = client.inlay_hints(&main, 10).iter().map(type_hint).collect();
    let expected = [
        ("i32", (2, 4), Some("i32 ")),
        ("f64", (3, 8), Some("f64 ")),
        ("u8", (5, 4), None),
        ("u1", (5, 7), None),
        ("i32", (6, 8), Some("i32 ")),
        ("i32", (7, 26), Some("i32 ")),
    ];
    let expected: Vec<_> = expected.iter().map(|(l, p, e)| (l.to_string(), *p, e.map(str::to_string))).collect();
    assert_eq!(hints, expected);
    let hint = &client.inlay_hints(&main, 3)[0];
    assert_eq!(hint["kind"], json!(1), "a type hint: {hint}");
    assert_eq!(hint["paddingRight"], json!(true), "separated from the name: {hint}");
    client.shutdown();
}

/// A written generic type without its type arguments shows the inferred ones after the type name, clickable to
/// write them; long types are cut off in the label but written in full.
#[test]
fn inferred_type_arguments_show_after_the_type() {
    let main = uri(&workspace("type_argument_hints").join("main.oof"));
    let mut client = Client::start();
    let text = "use std.collections::{Map, Set}\nu8 main() {\n    Map m = for i in 0..10usize { (i, f\"{i}\") }\n    \
                Set s = [1, 2]\n    Map deep = for i in 0..2usize { (f\"{i}\", [[i]]) }\n    \
                (m.len() +% s.len() +% deep.len()) as u8\n}\n";
    client.open(&main, text);
    assert_eq!(client.diagnostics(&main), Vec::<Value>::new());
    let hints = client.inlay_hints(&main, 7);
    let found: Vec<_> = hints.iter().map(type_hint).collect();
    let hint = |label: &str, at, edit: &str| (label.to_string(), at, Some(edit.to_string()));
    let deep = "[[char], [[usize; 1]; 1]]";
    let expected = vec![
        hint("[usize, [char]]", (2, 7), "[usize, [char]]"),
        hint("usize", (2, 16), "usize "),
        hint("[i32]", (3, 7), "[i32]"),
        hint(deep, (4, 7), deep),
        hint("usize", (4, 19), "usize "),
    ];
    assert_eq!(found, expected, "the `for` variables get their types too");
    assert_eq!(hints[0]["paddingRight"], Value::Null, "attached to the type name: {hints:#?}");
    client.shutdown();
}

/// Long types are cut off with `…` in the label; clicking still writes the whole type, which the tooltip names.
#[test]
fn long_type_hints_are_cut_off() {
    let main = uri(&workspace("type_hints_long").join("main.oof"));
    let mut client = Client::start();
    let text = "u8 main() {\n    rows := [(1u64, [true], 'c', 2.5f32, -1i16)]\n    rows.len as u8\n}\n";
    client.open(&main, text);
    assert_eq!(client.diagnostics(&main), Vec::<Value>::new());
    let hints = client.inlay_hints(&main, 4);
    let (label, _, edit) = type_hint(&hints[0]);
    let full = "[(u64, [u1; 1], char, f32, i16); 1]";
    assert_eq!(label, "[(u64, [u1; 1], char, f32, i1…", "{hints:#?}");
    assert_eq!(edit, Some(format!("{full} ")), "written in full");
    assert!(hints[0]["tooltip"].as_str().unwrap().contains(full), "{hints:#?}");
    client.shutdown();
}

/// A `for &x` variable shows the linked element type after the `&`, so that it reads (and clicking writes) the
/// equivalent `for &T x`.
#[test]
fn link_loop_variables_show_the_linked_type() {
    let main = uri(&workspace("type_hints_for_link").join("main.oof"));
    let mut client = Client::start();
    let text = "u8 main() {\n    mut n := 0u8\n    for &e in [1u8, 2] { n +%= *e }\n    n\n}\n";
    client.open(&main, text);
    assert_eq!(client.diagnostics(&main), Vec::<Value>::new());
    let hints: Vec<_> = client.inlay_hints(&main, 5).iter().map(type_hint).collect();
    let expected = [("u8", (1, 8), "u8 "), ("u8", (2, 9), "u8 ")];
    let expected: Vec<_> = expected.iter().map(|(l, p, e)| (l.to_string(), *p, Some(e.to_string()))).collect();
    assert_eq!(hints, expected);
    client.shutdown();
}

/// `oof.inlayHints.types.enabled` (or the short form `types`) switches the type hints off (initialization option or
/// configuration change).
#[test]
fn type_hints_can_be_switched_off() {
    let main = uri(&workspace("type_hints_off").join("main.oof"));
    let mut client = Client::start_with(json!({ "inlayHints": { "types": false } }));
    let text = "u8 main() {\n    x := 32u8\n    x\n}\n";
    client.open(&main, text);
    assert_eq!(client.diagnostics(&main), Vec::<Value>::new());
    assert_eq!(client.inlay_hints(&main, 4), Vec::<Value>::new(), "off from the start");
    let on = json!({ "settings": { "oof": { "inlayHints": { "types": true } } } });
    client.notify("workspace/didChangeConfiguration", on);
    assert_eq!(client.inlay_hints(&main, 4).iter().map(type_hint).next().unwrap().0, "u8", "switched on");
    client.shutdown();
}

/// Where the initializer names the type (`Command("ls")`, `Instant::now()`), the variable gets its type hint only
/// with `oof.inlayHints.types.whenObvious` (initialization option or configuration change); pattern bindings and
/// `catch e` get none in either case.
#[test]
fn obvious_type_hints_follow_their_setting() {
    let main = uri(&workspace("type_hints_obvious").join("main.oof"));
    let mut client = Client::start();
    let text = "use std.num\nuse std.process::Command\nuse std.time::Instant\n\nu8 main() {\n    \
                cmd := Command(\"ls\")\n    start := Instant::now()\n    \
                if some(x) = 1u8.try_add(2) { discard x }\n    \
                n := u8::parse(\"x\") catch e { if e == num::ParseErr::Empty { 1 } else { 2 } }\n    \
                discard cmd\n    discard start\n    n\n}\n";
    client.open(&main, text);
    let errors: Vec<_> = client.diagnostics(&main).into_iter().filter(|d| d["severity"] == json!(1)).collect();
    assert_eq!(errors, Vec::<Value>::new());
    let labels = |client: &mut Client| -> Vec<_> {
        client.inlay_hints(&main, 13).iter().map(type_hint).map(|(label, (line, _), _)| (label, line)).collect()
    };
    let n = ("u8".to_string(), 8);
    assert_eq!(labels(&mut client), vec![n.clone()], "off by default");
    let on = json!({ "settings": { "oof": { "inlayHints": { "types": { "enabled": true, "whenObvious": true } } } } });
    client.notify("workspace/didChangeConfiguration", on);
    let expected = vec![("Command".to_string(), 5), ("Instant".to_string(), 6), n];
    assert_eq!(labels(&mut client), expected, "switched on: still none for `x` and `e`");
    client.shutdown();
}

/// A check at the end of a scope is reported at its closing brace (not the whole block), with the declaration of
/// the destroyed variable and the creation of the counted link as related locations; places in temporaries are
/// named by where their values go. (`head` is destroyed before `tail`, whose successor links back to it.)
#[test]
fn scope_end_checks_point_at_the_closing_brace() {
    let main = uri(&workspace("scope_end_check").join("main.oof"));
    let text = "struct Node[T](?*mut Node[T] next, ?&mut Node[T] prev, T value)\n\nu8 main() {\n    \
                mut tail := Node(none, none, 0)\n    {\n        mut head := Node(none, none, 1)\n        \
                tail.next = new Node(none, &mut head, 2)\n    }\n    0\n}\n";
    let mut client = Client::start();
    client.open(&main, text);
    let diagnostics = client.diagnostics(&main);
    let check = diagnostics.iter().find(|d| d["message"].as_str().unwrap().contains("check L0002")).expect("the check");
    assert_eq!(check["range"]["start"], json!({ "line": 7, "character": 4 }), "{check}");
    assert_eq!(check["range"]["end"], json!({ "line": 7, "character": 5 }), "{check}");
    // the explanation is in the hover at the brace, not in the message
    let hover = client.hover(&main, text, "}\n    0", 0).unwrap();
    assert!(hover.contains("fields of the objects `tail` owns can hold links to `head`"), "{hover}");
    let related: Vec<(u64, String)> = check["relatedInformation"]
        .as_array()
        .unwrap()
        .iter()
        .map(|r| (r["location"]["range"]["start"]["line"].as_u64().unwrap(), r["message"].as_str().unwrap().to_string()))
        .collect();
    assert!(related.contains(&(5, "`head` is declared here".to_string())), "{related:?}");
    // D133: the bookkeeping the check needs is part of its diagnostic, not one of its own
    let counts = "counts the link stored in the new `Node[i32]` in `tail.next` so that the check in line 8 can see it";
    assert!(related.iter().any(|(l, m)| *l == 6 && m.contains(counts)), "{related:?}");
    assert!(diagnostics.iter().all(|d| !d["message"].as_str().unwrap().contains("bookkeeping")), "{diagnostics:#?}");
    client.shutdown();
}

/// D141: a diagnostic about a `lock` block is located at its header `lock a as mut x`, never the whole block, and
/// the locks the block takes are not reported as runtime operations.
#[test]
fn lock_diagnostics_point_at_the_header() {
    let main = uri(&workspace("lock_header").join("main.oof"));
    let text = "u8 main() {\n    sync i64 a = 1\n    sync i64 b = 2\n    lock a as mut x {\n        \
                lock b as mut y { y += x }\n    }\n    0\n}\n";
    let mut client = Client::start();
    client.open(&main, text);
    let diagnostics = client.diagnostics(&main);
    let error = diagnostics.iter().find(|d| d["severity"] == json!(1)).expect("the deadlock error");
    assert_eq!(error["range"]["start"], position(text, "lock b", 0), "{error}");
    assert_eq!(error["range"]["end"], position(text, " { y", 0), "{error}");
    let outer = &error["relatedInformation"][0]["location"]["range"];
    assert_eq!((&outer["start"], &outer["end"]), (&position(text, "lock a", 0), &position(text, " {\n        lock b", 0)));
    assert!(diagnostics.iter().all(|d| !d["message"].as_str().unwrap().contains("acquire the lock")), "{diagnostics:#?}");
    client.shutdown();
}

/// A postcondition that does not hold is underlined itself; the return that breaks it is the related information.
#[test]
fn postcondition_errors_underline_the_postcondition() {
    let main = uri(&workspace("postcondition").join("main.oof"));
    let text = "u8 add(u8 a: a > 10 && a < 20, u8 b: b > 10 && b < 20) ensure add > 22 {\n    a + b\n}\nu8 main() { 0 }\n";
    let mut client = Client::start();
    client.open(&main, text);
    let diagnostics = client.diagnostics(&main);
    let error = diagnostics.iter().find(|d| d["severity"] == json!(1)).expect("the postcondition error");
    assert_eq!(error["range"], range_of(text, "add > 22", 0), "{error}");
    assert!(error["message"].as_str().unwrap().starts_with("the postcondition `add > 22` of `add` does not hold"), "{error}");
    assert!(error["message"].as_str().unwrap().contains("counterexample: for `a = 11`, `b = 11` the result is 22"), "{error}");
    let related = &error["relatedInformation"][0];
    assert_eq!(related["location"]["range"], range_of(text, "a + b", 0), "{error}");
    assert_eq!(related["message"], json!("returns `a + b` here"));
    client.shutdown();
}

/// The errors among the diagnostics of `uri`, as (start position, message), checked to point at the `@`-attribute
/// `attr` (the first line of `text`) as their related information.
fn capability_errors(client: &mut Client, uri: &str, text: &str, attr: &str) -> Vec<(Value, String)> {
    let diagnostics = client.diagnostics(uri);
    let errors: Vec<&Value> = diagnostics.iter().filter(|d| d["severity"] == json!(1)).collect();
    for e in &errors {
        assert_eq!(e["relatedInformation"][0]["location"]["range"]["start"], position(text, attr, 0), "{e}");
        assert_eq!(e["relatedInformation"][0]["message"], json!(format!("`{attr}` is declared here")), "{e}");
    }
    errors.iter().map(|e| (e["range"]["start"].clone(), e["message"].as_str().unwrap().to_string())).collect()
}

/// Every operation of a `@nopanic` function that may panic is an error of its own, at the operation, with the
/// explanation and quick fix of its runtime check; the function itself is not marked as well.
#[test]
fn nopanic_violations_are_marked_at_every_site() {
    let main = uri(&workspace("nopanic_sites").join("main.oof"));
    let text = "@nopanic\nu32 ratio(u32 a, u32 b) {\n    x := a + b\n    x / b\n}\nu8 main() {\n    _r := ratio(6, 2)\n    0\n}\n";
    let mut client = Client::start();
    client.open(&main, text);
    let errors = capability_errors(&mut client, &main, text, "@nopanic");
    assert_eq!(errors.len(), 2, "{errors:#?}");
    let (overflow, division) = (&errors[0], &errors[1]);
    assert_eq!(overflow.0, position(text, "a + b", 0));
    assert!(overflow.1.starts_with("this may panic, but `ratio` is declared `@nopanic`: an integer overflow is not excluded"), "{}", overflow.1);
    assert!(overflow.1.contains("What is checked: the program checks at run time that the result of"), "{}", overflow.1);
    assert_eq!(division.0, position(text, "x / b", 0));
    assert!(division.1.contains("How to remove it: add the precondition `b != 0`"), "{}", division.1);
    let at = position(text, "x / b", 0);
    let params = json!({ "textDocument": { "uri": main }, "range": { "start": at, "end": at }, "context": { "diagnostics": [] } });
    let actions = client.request("textDocument/codeAction", params);
    assert_eq!(actions[0]["title"], json!("Add the precondition `b != 0`"), "{actions:#}");
    client.shutdown();
}

/// A call of a function that may panic is an error at the call in a `@nopanic` function, naming the callee.
#[test]
fn nopanic_violations_are_marked_at_calls() {
    let main = uri(&workspace("nopanic_calls").join("main.oof"));
    let text = "u32 add(u32 a, u32 b) { a + b }\n@nopanic\nu32 next(u32 a) {\n    add(a, 1)\n}\n\
                u8 main() {\n    _r := next(1)\n    0\n}\n";
    let mut client = Client::start();
    client.open(&main, text);
    let errors = capability_errors(&mut client, &main, text, "@nopanic");
    assert_eq!(errors.len(), 1, "{errors:#?}");
    assert_eq!(errors[0].0, position(text, "add(a, 1)", 0));
    let headline = "this may panic, but `next` is declared `@nopanic`: calls `add`, which may panic";
    assert!(errors[0].1.starts_with(headline), "{}", errors[0].1);
    client.shutdown();
}

/// An allocation in a `@noalloc` function and a contended lock in a `@nowait` function are errors at themselves.
#[test]
fn noalloc_and_nowait_violations_are_marked_at_their_sites() {
    let main = uri(&workspace("noalloc_nowait_sites").join("main.oof"));
    let text = "struct Node(i32 v)\n@noalloc\ni32 fresh() {\n    n := new Node(7)\n    n.v\n}\n\
                sync [i64] log = new [i64]\n@nowait\nu0 record() {\n    lock log as mut l { l.push(1) }\n}\n\
                u8 main() {\n    p := thread::spawn { record() }\n    record()\n    p->join()\n    fresh() as u8\n}\n\
                use std.thread\n";
    let mut client = Client::start();
    client.open(&main, text);
    let diagnostics = client.diagnostics(&main);
    let errors: Vec<&Value> = diagnostics.iter().filter(|d| d["severity"] == json!(1)).collect();
    assert_eq!(errors.len(), 2, "{diagnostics:#?}");
    let alloc = errors.iter().find(|e| e["message"].as_str().unwrap().contains("`@noalloc`")).expect("the allocation");
    assert_eq!(alloc["range"]["start"], position(text, "new Node", 0), "{alloc}");
    assert!(alloc["message"].as_str().unwrap().starts_with("this may allocate, but `fresh` is declared `@noalloc`"), "{alloc}");
    let wait = errors.iter().find(|e| e["message"].as_str().unwrap().contains("`@nowait`")).expect("the lock");
    assert_eq!(wait["range"]["start"], position(text, "lock log", 0), "{wait}");
    assert!(wait["message"].as_str().unwrap().contains("acquires a lock that another thread may hold"), "{wait}");
    client.shutdown();
}

#[test]
fn unsaved_modules_are_checked_with_their_program() {
    let dir = workspace("modules");
    std::fs::write(dir.join("util.oof"), "pub u8 answer() { 42 }\n").unwrap();
    let (main, util) = (uri(&dir.join("main.oof")), uri(&dir.join("util.oof")));
    let mut client = Client::start();
    client.open(&main, "use .util\n\nu8 main() { util::answer() }\n");
    assert_eq!(client.diagnostics(&main), Vec::<Value>::new());
    // the unsaved contents of the module are checked, not the file on disk
    client.open(&util, "pub u8 answer() { true }\n");
    let diagnostics = client.diagnostics(&util);
    assert_eq!(diagnostics.len(), 1, "{diagnostics:#?}");
    assert_eq!(diagnostics[0]["severity"], json!(1));
    // closing the module brings back the file on disk, which has no errors
    client.close(&util);
    assert_eq!(client.diagnostics(&util), Vec::<Value>::new());
    client.shutdown();
}

/// The position (line, UTF-16 character) of the `n`-th occurrence (from 0) of `needle` in `text`.
fn position(text: &str, needle: &str, n: usize) -> Value {
    let offset = text.match_indices(needle).nth(n).unwrap_or_else(|| panic!("no occurrence {n} of `{needle}`")).0;
    let line_start = text[..offset].rfind('\n').map_or(0, |i| i + 1);
    let line = text[..offset].matches('\n').count();
    json!({ "line": line, "character": text[line_start..offset].encode_utf16().count() })
}

/// The LSP range of the `n`-th occurrence of `needle` (on one line) in `text`.
fn range_of(text: &str, needle: &str, n: usize) -> Value {
    let start = position(text, needle, n);
    let end = start["character"].as_u64().unwrap() + needle.encode_utf16().count() as u64;
    json!({ "start": start, "end": { "line": start["line"], "character": end } })
}

/// The parameters of a request about the `n`-th occurrence of `needle` in the document `uri` with contents `text`.
fn at(uri: &str, text: &str, needle: &str, n: usize) -> Value {
    json!({ "textDocument": { "uri": uri }, "position": position(text, needle, n) })
}

impl Client {
    /// The markdown text of the hover at the `n`-th occurrence of `needle`, or `None` if there is no hover.
    fn hover(&mut self, uri: &str, text: &str, needle: &str, n: usize) -> Option<String> {
        let result = self.request("textDocument/hover", at(uri, text, needle, n));
        result["contents"]["value"].as_str().map(str::to_string)
    }
}

#[test]
fn the_capabilities_include_the_navigation_and_editing_requests() {
    let client = Client::start();
    for capability in ["hoverProvider", "definitionProvider", "referencesProvider", "documentSymbolProvider"] {
        assert_eq!(client.capabilities[capability], json!(true), "{capability}: {}", client.capabilities);
    }
    let capabilities = &client.capabilities;
    assert_eq!(capabilities["renameProvider"]["prepareProvider"], json!(true));
    assert_eq!(capabilities["completionProvider"]["triggerCharacters"], json!([".", ":", ">", "@", "(", ","]));
    assert_eq!(capabilities["semanticTokensProvider"]["full"], json!(true));
    assert_eq!(capabilities["inlayHintProvider"], json!(true));
    assert_eq!(capabilities["codeLensProvider"]["resolveProvider"], json!(false));
    client.shutdown();
}

#[test]
fn hover_shows_types_signatures_docs_and_remaining_checks() {
    let main = uri(&workspace("hover").join("main.oof"));
    let text = "/// A point on the grid.\n@copy struct Point(i32 x, i32 y)\n\n/// Adds the coordinates.\ni32 sum(Point p) {\n    return p.x + p.y\n}\n\n\
                u8 main() {\n    a := [1, 2, 3]\n    p := Point(1, 2)\n    mut i := 0usize\n    while i < 5 { _x := a[i]; i += 1 }\n    return sum(p) as u8\n}\n";
    let mut client = Client::start();
    client.open(&main, text);
    // the remaining runtime checks are known once the diagnostics are published
    assert_eq!(client.diagnostics(&main).len(), 1);
    let point = client.hover(&main, text, "Point", 2).unwrap();
    assert!(point.contains("@copy struct Point(i32 x, i32 y)") && point.contains("A point on the grid."), "{point}");
    let sum = client.hover(&main, text, "sum", 1).unwrap();
    assert!(sum.contains("i32 sum(Point p)") && sum.contains("Adds the coordinates."), "{sum}");
    let field = client.hover(&main, text, "x", 1).unwrap();
    assert!(field.contains("i32 x") && field.contains("*field* in `Point`"), "{field}");
    // the inferred type of a local
    let p = client.hover(&main, text, "p :=", 0).unwrap();
    assert!(p.contains("Point p") && p.contains("*local variable* in `main`"), "{p}");
    let i = client.hover(&main, text, "i <", 0).unwrap();
    assert!(i.contains("mut usize i"), "{i}");
    // D145: unpacking through a link binds links
    let unpack = uri(&workspace("hover_unpack").join("main.oof"));
    let text2 = "@copy struct Point(i32 x, i32 y)\nu8 main() {\n    p := Point(1, 2)\n    px, py := &p\n    0\n}\n";
    client.open(&unpack, text2);
    client.diagnostics(&unpack);
    let px = client.hover(&unpack, text2, "px", 0).unwrap();
    assert!(px.contains("&i32 px"), "{px}");
    // the bounds check that remains at `a[i]`
    let index = client.hover(&main, text, "a[i]", 0).unwrap();
    assert!(index.contains("What is checked:"), "{index}");
    assert!(index.contains("How to remove it: iterate with `for x in a`"), "{index}");
    // no name and no check: no hover
    assert_eq!(client.hover(&main, text, "{\n    a :=", 0), None);
    client.shutdown();
}

/// D239: hover on the trait of an `@impl(Trait)` whose generator ran shows the generated code (the expansion view);
/// the generated code is no part of the document, so nothing is published beyond its end.
#[test]
fn hover_on_a_request_shows_the_generated_code() {
    let main = uri(&workspace("hover_expansion").join("main.oof"));
    let text = "use std.meta::{ Code, Struct }\ntrait Count { u32 count() }\n@implements(Count)\n\
                Code derive_count(&Struct s) {\n    code {\n        impl Count for $(s.ty.copy()) {\n            \
                u32 count() => 2\n        }\n    }\n}\n@impl(Count)\npub struct Point(i32 x, i32 y)\n\
                u8 main() { Point::count() as u8 }\n";
    let mut client = Client::start();
    client.open(&main, text);
    let diagnostics = client.diagnostics(&main);
    assert!(diagnostics.is_empty(), "{diagnostics:?}");
    let hover = client.hover(&main, text, "Count)\npub", 0).unwrap();
    assert!(hover.contains("**Generated** by `derive_count` for `@impl(Count)` on `Point`"), "{hover}");
    assert!(hover.contains("impl Count for Point {"), "{hover}");
    client.shutdown();
}

/// The settings of a generator in `@impl(Trait(..))` are its parameters: they are completed, and hover shows them.
#[test]
fn settings_of_generators_are_completed_and_shown() {
    let main = uri(&workspace("generator_settings").join("main.oof"));
    let program = |requests: &str| {
        format!(
            "use std.meta::{{ Code, Struct }}\ntrait Count {{ u32 count() }}\n@implements(Count)\n\
             Code derive_count(&Struct s, u1 strict = false, u8 depth = 4) {{\n    code {{\n        \
             impl Count for $(s.ty.copy()) {{\n            u32 count() => 2\n        }}\n    }}\n}}\n\
             @impl({requests})\npub struct Point(i32 x, i32 y)\nu8 main() {{ Point::count() as u8 }}\n"
        )
    };
    let mut client = Client::start();
    let text = program("Count(strict, depth = 2)");
    client.open(&main, &text);
    assert!(client.diagnostics(&main).is_empty());
    let hover = client.hover(&main, &text, "strict, depth = 2", 0).unwrap();
    assert!(hover.contains("u1 strict"), "{hover}");
    let text = program("Count(strict, )");
    client.change(&main, 2, &text);
    assert_eq!(client.completions_after(&main, &text, "Count(strict, ", 0), ["depth: u8 depth = 4"]);
    let text = program("Clone, ");
    client.change(&main, 3, &text);
    let items = client.completions_after(&main, &text, "@impl(Clone, ", 0);
    assert!(items.contains(&"Count: @impl(Count)".to_string()), "{items:?}");
    client.shutdown();
}

/// Hover over a function with a bare `!` shows the error set inferred from its body (D249).
#[test]
fn hover_shows_an_inferred_error_set() {
    let main = uri(&workspace("hover_inferred_errors").join("main.oof"));
    let text = "@copy enum E(A)\nu32 load(u32 n) ! {\n    if n == 0 { oof \"zero\" }\n    if n == 1 { oof::E::A }\n    n\n}\n\
                u8 main() {\n    discard load(2) catch 0\n    0\n}\n";
    let mut client = Client::start();
    client.open(&main, text);
    assert!(client.diagnostics(&main).is_empty());
    let load = client.hover(&main, text, "load", 0).unwrap();
    assert!(load.contains("u32 load(u32 n) !E | [char]  // inferred error set"), "{load}");
    client.shutdown();
}

/// Hover over a function names the tests whose system under test covers it (`@test(sut = ..)`, D-2026-12-21i): the
/// function itself, its type or its module.
#[test]
fn hover_names_the_tests_of_a_function() {
    let main = uri(&workspace("hover_sut").join("main.oof"));
    let text = "struct Stack(u32 n)\nimpl Stack { u0 mut.push() { this.n += 1 } }\nu32 twice(u32 x) { x * 2 }\n\
                u32 untested() { 1 }\n@test(sut = twice)\nu0 doubles() { }\n@test(sut = Stack)\nu0 pushes() { }\n\
                @test(sut = [twice, Stack::push])\nu0 both() { }\nu8 main() { 0 }\n";
    let mut client = Client::start();
    client.open(&main, text);
    client.diagnostics(&main);
    let twice = client.hover(&main, text, "twice", 0).unwrap();
    assert!(twice.contains("*tests*: 2 (`doubles`, `both`)"), "{twice}");
    let push = client.hover(&main, text, "push", 0).unwrap();
    assert!(push.contains("*tests*: 2 (`pushes`, `both`)"), "{push}");
    let untested = client.hover(&main, text, "untested", 0).unwrap();
    assert!(!untested.contains("*tests*"), "{untested}");
    client.shutdown();
}

/// Hover over a function that halts only once its inputs arrive says why: the wait for input it makes, or the call
/// that leads to one (D-2026-12-13b).
#[test]
fn hover_tells_why_a_function_halts_only_given_input() {
    let main = uri(&workspace("hover_halts_input").join("main.oof"));
    let text = "@halts(input)\nu32 next_byte() { 1 }\n\nu32 header() { next_byte() + 1 }\n\nu32 frame() { header() }\n\n\
                u8 main() { frame() as u8 }\n";
    let mut client = Client::start();
    client.open(&main, text);
    client.diagnostics(&main);
    let header = client.hover(&main, text, "header", 0).unwrap();
    let why = "`@halts(input)`, not `@halts`: `next_byte()`: a call of a function declared `@halts(input)` (line 4)";
    assert!(header.contains(why), "{header}");
    let frame = client.hover(&main, text, "frame", 0).unwrap();
    assert!(frame.contains("`@halts(input)`, not `@halts`: calls `header` (line 6), which waits for input"), "{frame}");
    let next = client.hover(&main, text, "next_byte", 0).unwrap();
    assert!(next.contains("*inferred*: `@pure` `@nopanic` `@noalloc` `@nowait` `@halts`"), "{next}");
    assert!(next.contains("*declared*: `@halts(input)`") && !next.contains("not `@halts`"), "{next}");
    client.shutdown();
}

/// The attributes the compiler infers for a function, at its declaration and its calls: a pure division of
/// floats keeps every capability, a division of integers may panic, and a function that writes text has side effects.
const ATTRIBUTES: &str = "use std.io\n\nf32 div(f32 a, f32 b) {\n    a / b\n}\n\nu32 idiv(u32 a, u32 b) {\n    a / b\n}\n\n\
                          @nopanic\nu32 one() { 1 }\n\nu0 greet() { io::println(\"hi\") }\n\n\
                          u8 main() {\n    assume div(6.0, 3.0) == 2.0\n    greet()\n    (idiv(6, 3) + one()) as u8\n}\n";

#[test]
fn hover_shows_the_inferred_attributes_of_functions() {
    let main = uri(&workspace("hover_attributes").join("main.oof"));
    let mut client = Client::start();
    client.open(&main, ATTRIBUTES);
    client.diagnostics(&main);
    let all = "*inferred*: `@pure` `@nopanic` `@noalloc` `@nowait` `@halts`";
    let declaration = client.hover(&main, ATTRIBUTES, "div", 0).unwrap();
    assert!(declaration.contains(all) && !declaration.contains("not `"), "{declaration}");
    let call = client.hover(&main, ATTRIBUTES, "div(6.0", 0).unwrap();
    assert!(call.contains(all), "{call}");
    let one = client.hover(&main, ATTRIBUTES, "one", 0).unwrap();
    assert!(one.contains("*inferred*: `@pure` `@noalloc` `@nowait` `@halts` · *declared*: `@nopanic`"), "{one}");
    let idiv = client.hover(&main, ATTRIBUTES, "idiv", 0).unwrap();
    let why = "not `@nopanic`: `a / b`: a division by zero (or an overflow) is not excluded (line 8)";
    assert!(idiv.contains(why), "{idiv}");
    let greet = client.hover(&main, ATTRIBUTES, "greet", 0).unwrap();
    assert!(greet.contains("not `@pure`: `io::println(\"hi\")`: writes text (I/O) (line 14)"), "{greet}");
    let caller = client.hover(&main, ATTRIBUTES, "main", 0).unwrap();
    assert!(caller.contains("not `@pure`: calls `greet` (line 18), which has side effects"), "{caller}");
    assert!(caller.contains("not `@nopanic`: the runtime condition check S0001 may fail"), "{caller}");
    client.shutdown();
}

/// The labels of the inlay hints of `uri` in its first `lines` lines, with their lines.
fn hint_labels(client: &mut Client, uri: &str, lines: u32) -> Vec<(String, u64)> {
    let hints = client.inlay_hints(uri, lines);
    hints.iter().map(|h| (h["label"].as_str().unwrap().to_string(), h["position"]["line"].as_u64().unwrap())).collect()
}

/// With `oof.inferredAttributes` set to `inlay`, the inferred attributes a function does not declare show before its
/// return type, with the hover section as the tooltip, and there are no code lenses; `off` shows neither.
#[test]
fn inferred_attributes_show_as_inlay_hints_if_set() {
    let main = uri(&workspace("attribute_hints").join("main.oof"));
    let mut client = Client::start_with(json!({ "inlayHints": { "types": false }, "inferredAttributes": "inlay" }));
    client.open(&main, ATTRIBUTES);
    client.diagnostics(&main);
    let hints = client.inlay_hints(&main, 21);
    let div = hints.iter().find(|h| h["position"] == json!({ "line": 2, "character": 0 })).expect("a hint at `div`");
    assert_eq!(div["label"], json!("@pure @nopanic @noalloc @nowait @halts"));
    assert!(div["tooltip"].as_str().unwrap().contains("*inferred*"), "{div}");
    let labels = hint_labels(&mut client, &main, 21);
    assert!(labels.contains(&("@pure @noalloc @nowait @halts".to_string(), 11)), "`one` declares `@nopanic`: {labels:?}");
    assert_eq!(client.code_lenses(&main), Vec::<Value>::new(), "no code lenses");
    let off = json!({ "settings": { "oof": { "inferredAttributes": "off" } } });
    client.notify("workspace/didChangeConfiguration", off);
    assert_eq!(client.inlay_hints(&main, 21), Vec::<Value>::new(), "switched off");
    assert_eq!(client.code_lenses(&main), Vec::<Value>::new(), "switched off");
    client.shutdown();
}

/// Functions with and without written attributes: `whole` declares every attribute it has, `one` one of them, the
/// method `half` none (it is indented), and `idiv` may panic.
const LENSES: &str = "struct Meter(f32 v)\n\nimpl Meter {\n    f32 half(Self self) { self.v / 2.0 }\n}\n\n\
                      u32 idiv(u32 a, u32 b) {\n    a / b\n}\n\n\
                      @nopanic\nu32 one() { 1 }\n\n\
                      @pure\n@nopanic\n@noalloc\n@nowait\n@halts\nu32 whole() { 2 }\n\n\
                      u8 main() {\n    m := Meter(4.0)\n    (idiv(6, 3) + one() + whole()) as u8 + m->half() as u8\n}\n";

impl Client {
    /// The code lenses of `uri`.
    fn code_lenses(&mut self, uri: &str) -> Vec<Value> {
        let lenses = self.request("textDocument/codeLens", json!({ "textDocument": { "uri": uri } }));
        lenses.as_array().expect("code lenses").clone()
    }

    /// The next request the server sends to the client with the method `method` (skipping other messages).
    fn server_request(&mut self, method: &str) -> Value {
        loop {
            let message = self.receive();
            if message["method"] == json!(method) && message.get("id").is_some() {
                return message;
            }
        }
    }
}

/// Whether none of `diagnostics` is an error.
fn no_errors(diagnostics: &[Value]) -> bool {
    diagnostics.iter().all(|d| d["severity"] != json!(1))
}

/// The titles of the code lenses on the line `line`, in order.
fn lens_titles(lenses: &[Value], line: u64) -> Vec<String> {
    let on_line = lenses.iter().filter(|l| l["range"]["start"]["line"] == json!(line));
    on_line.map(|l| l["command"]["title"].as_str().unwrap().to_string()).collect()
}

/// The text that the code lens titled `title` on the line `line` inserts into `uri`, with the position it inserts at.
fn lens_insertion(lenses: &[Value], uri: &str, line: u64, title: &str) -> (Value, String) {
    let lens = lenses.iter().find(|l| l["range"]["start"]["line"] == json!(line) && l["command"]["title"] == json!(title));
    let command = &lens.unwrap_or_else(|| panic!("no lens `{title}` on line {line}: {lenses:#?}"))["command"];
    assert_eq!(command["command"], json!("oof.insertAttributes"));
    let edit = &command["arguments"][0]["changes"][uri][0];
    assert_eq!(edit["range"]["start"], edit["range"]["end"], "an insertion");
    (edit["range"]["start"].clone(), edit["newText"].as_str().unwrap().to_string())
}

/// By default the inferred attributes a function does not declare show as code lenses above it, one per attribute
/// and one that inserts them all, each written on a line of its own above the signature, with its indentation. A
/// function that declares all of its attributes has no lenses.
#[test]
fn inferred_attributes_show_as_code_lenses() {
    let main = uri(&workspace("attribute_lenses").join("main.oof"));
    let mut client = Client::start();
    client.open(&main, LENSES);
    assert!(no_errors(&client.diagnostics(&main)));
    assert!(client.inlay_hints(&main, 30).iter().all(|h| !h["label"].as_str().unwrap_or("").contains('@')));
    let lenses = client.code_lenses(&main);
    let all = ["inferred: @pure", "@nopanic", "@noalloc", "@nowait", "@halts", "insert all"];
    assert_eq!(lens_titles(&lenses, 3), all, "the method `half`");
    let tooltips: Vec<&str> = lenses.iter().map(|l| l["data"]["tooltip"].as_str().unwrap()).collect();
    assert!(tooltips[2].contains("never allocates memory") && tooltips[2].contains("Click to write @noalloc"), "{tooltips:#?}");
    assert!(tooltips[4].contains("Why: it has no loop, and it calls no other function."), "{tooltips:#?}");
    assert!(tooltips[5].ends_with("@pure, @nopanic, @noalloc, @nowait, @halts."), "{tooltips:#?}");
    let (at, text) = lens_insertion(&lenses, &main, 3, "@noalloc");
    assert_eq!((at, text.as_str()), (json!({ "line": 3, "character": 0 }), "    @noalloc\n"));
    let (_, text) = lens_insertion(&lenses, &main, 3, "insert all");
    assert_eq!(text, "    @pure\n    @nopanic\n    @noalloc\n    @nowait\n    @halts\n");
    let idiv = ["inferred: @pure", "@noalloc", "@nowait", "@halts", "insert all"];
    assert_eq!(lens_titles(&lenses, 6), idiv, "`idiv` may panic");
    let one = ["inferred: @pure", "@noalloc", "@nowait", "@halts", "insert all"];
    assert_eq!(lens_titles(&lenses, 10), one, "`one` declares `@nopanic`: the lens is above its attribute");
    let (at, text) = lens_insertion(&lenses, &main, 10, "inferred: @pure");
    assert_eq!((at, text.as_str()), (json!({ "line": 11, "character": 0 }), "@pure\n"), "below the written attribute");
    assert_eq!(lens_titles(&lenses, 13), Vec::<String>::new(), "`whole` declares every attribute");
    client.shutdown();
}

/// A struct or enum that is inferred to be a copy type has a code lens that writes `@copy` above all its attributes; with
/// several types on a line, the lens names its type. Hover says so too.
#[test]
fn inferred_copy_types_have_a_code_lens() {
    let main = uri(&workspace("copy_lenses").join("main.oof"));
    let text = "pub struct Point(i32 x)\n    @impl(Fmt)\n    enum Kind(A(u8 v), B)\nstruct P(u8 x); struct Q(u8 y)\n\
                @copy\nstruct C(u8 x)\n@affine\nstruct A(u8 x)\nstruct N([char] s, pub enum Part(L(u8 v), R) part)\nstruct Box[T](T v)\nstruct W(&mut u8 x)\n\
                u8 main() { 0 }\n";
    let mut client = Client::start();
    client.open(&main, text);
    client.diagnostics(&main);
    let lenses: Vec<Value> = client.code_lenses(&main).into_iter().filter(|l| l.to_string().contains("@copy")).collect();
    assert_eq!(lens_titles(&lenses, 0), ["inferred: @copy"]);
    assert_eq!(lens_titles(&lenses, 1), ["inferred: @copy"], "above the attributes");
    assert_eq!(lens_titles(&lenses, 3), ["inferred for P: @copy", "inferred for Q: @copy"]);
    // a type declared inside a struct
    let line = text.lines().position(|l| l.contains("Part")).unwrap() as u64;
    assert_eq!(lens_titles(&lenses, line), ["inferred for N::Part: @copy"]);
    let (at, text_) = lens_insertion(&lenses, &main, line, "inferred for N::Part: @copy");
    assert_eq!((at, text_.as_str()), (json!({ "line": line, "character": 19 }), "@copy\n"));
    assert_eq!(lenses.len(), 5, "{lenses:#?}");
    let (at, text_) = lens_insertion(&lenses, &main, 1, "inferred: @copy");
    assert_eq!((at, text_.as_str()), (json!({ "line": 1, "character": 4 }), "@copy\n    "));
    let (at, text_) = lens_insertion(&lenses, &main, 3, "inferred for Q: @copy");
    assert_eq!((at, text_.as_str()), (json!({ "line": 3, "character": 16 }), "@copy\n"));
    assert!(lenses[0]["data"]["tooltip"].as_str().unwrap().contains("Click to write @copy"));
    let point = client.hover(&main, text, "Point", 0).unwrap();
    assert!(point.contains("// inferred: @copy") && point.contains("Other modules can rely on"), "{point}");
    let generic = client.hover(&main, text, "Box", 0).unwrap();
    assert!(generic.contains("// copied if T can be copied"), "{generic}");
    let affine = client.hover(&main, text, "A(u8 x", 0).unwrap();
    assert!(affine.contains("@affine struct A") && !affine.contains("inferred"), "{affine}");
    client.shutdown();
}

/// Clicking a code lens runs `oof.insertAttributes`, and the server has the client apply the edit of the lens.
#[test]
fn code_lens_commands_have_the_client_apply_their_edit() {
    let main = uri(&workspace("attribute_lens_command").join("main.oof"));
    let mut client = Client::start();
    assert_eq!(client.capabilities["executeCommandProvider"]["commands"], json!(["oof.insertAttributes"]));
    client.open(&main, LENSES);
    client.diagnostics(&main);
    let lenses = client.code_lenses(&main);
    let lens = lenses.iter().find(|l| l["command"]["title"] == json!("@halts")).unwrap();
    let command = &lens["command"];
    let params = json!({ "command": command["command"], "arguments": command["arguments"] });
    client.next_id += 1;
    let id = client.next_id;
    client.send(json!({ "jsonrpc": "2.0", "id": id, "method": "workspace/executeCommand", "params": params }));
    let apply = client.server_request("workspace/applyEdit");
    assert_eq!(apply["params"]["edit"], command["arguments"][0]);
    let unknown = json!({ "command": "oof.unknown", "arguments": [] });
    let response = client.response("workspace/executeCommand", unknown);
    assert_eq!(response["error"]["code"], json!(-32602), "{response}");
    client.shutdown();
}

/// Writing one of the inferred attributes takes only that one out of the lenses, also while the back end has not
/// run on the new text yet; the client is asked to request the lenses and hints again once it ran. A written
/// attribute that does not hold is an error, and the lenses keep the other attributes.
#[test]
fn written_attributes_leave_the_other_lenses() {
    let main = uri(&workspace("attribute_lens_edits").join("main.oof"));
    let refresh = json!({ "workspace": { "codeLens": { "refreshSupport": true }, "inlayHint": { "refreshSupport": true } } });
    let mut client = Client::start_with_capabilities(Value::Null, refresh);
    client.open(&main, LENSES);
    client.diagnostics(&main);
    client.server_request("workspace/codeLens/refresh");
    let half = |client: &mut Client| lens_titles(&client.code_lenses(&main), 3);
    let written = LENSES.replace("    f32 half", "    @nowait\n    f32 half");
    client.change(&main, 2, &written);
    let rest = ["inferred: @pure", "@nopanic", "@noalloc", "@halts", "insert all"];
    assert_eq!(half(&mut client), rest, "before the back end ran");
    assert!(no_errors(&client.diagnostics(&main)));
    client.server_request("workspace/inlayHint/refresh");
    assert_eq!(half(&mut client), rest, "after the back end ran");
    let failing = LENSES.replace("u32 idiv", "@nopanic\nu32 idiv");
    client.change(&main, 3, &failing);
    let diagnostics = client.diagnostics(&main);
    assert!(diagnostics.iter().any(|d| d["message"].as_str().unwrap().contains("declared `@nopanic`")), "{diagnostics:#?}");
    let idiv = ["inferred: @pure", "@noalloc", "@nowait", "@halts", "insert all"];
    assert_eq!(lens_titles(&client.code_lenses(&main), 6), idiv, "the lenses of `idiv` stay");
    client.shutdown();
}

/// Hover over a keyword, an attribute or a sigil explains it, with an example and the page of the reference;
/// names keep their own hover (over `impl`, the keyword and the impl block are both shown).
#[test]
fn hover_explains_keywords_attributes_and_sigils() {
    let main = uri(&workspace("hover_syntax").join("main.oof"));
    let text = "use std.io\nextern \"C\" {\n    @nowait #mut u8 malloc(usize n)\n    u0 free(#mut u8 p)\n}\n\
                @linear\nstruct Res(i32 id)\nimpl Res {\n    @implicit(on_error) pub u0 give_up(Self self) {}\n}\n\
                u8 main() {\n    sync n := 0\n    lock n as mut v { v += 1 }\n    \
                #own u8 p = unsafe malloc(8) as #own u8\n    unsafe free(p)\n    ?u32 o = none\n    k := o else 7\n    \
                return 0\n}\n";
    let mut client = Client::start();
    client.open(&main, text);
    client.diagnostics(&main);
    let hover = |client: &mut Client, needle: &str| client.hover(&main, text, needle, 0).unwrap_or_default();
    let nowait = hover(&mut client, "@nowait");
    assert!(nowait.starts_with("**`@nowait`** · *attribute on functions* · *since 0.0.13 (preview)*"), "{nowait}");
    assert!(nowait.contains("never blocks") && nowait.ends_with("Language reference: Capabilities"), "{nowait}");
    let on_error = hover(&mut client, "on_error");
    assert!(on_error.starts_with("**`@implicit(on_error)`**") && on_error.contains("only where an error exit"), "{on_error}");
    assert!(on_error.contains("Language reference: "), "{on_error}");
    let lock = hover(&mut client, "lock");
    assert!(lock.contains("**`lock x as [mut | frame] v, .. { .. }`** · *preview since 0.0.1*"), "{lock}");
    assert!(lock.contains("```oof\nlock counter as mut c") && lock.contains("Language reference: "), "{lock}");
    let r#unsafe = hover(&mut client, "unsafe malloc");
    assert!(r#unsafe.contains("An unsafe context") && r#unsafe.contains("Language reference: "), "{unsafe}");
    let own = hover(&mut client, "own u8 p");
    assert!(own.starts_with("**`#own T`** · *since 0.0.7*") && own.contains("linear"), "{own}");
    let fallback = hover(&mut client, "else");
    assert!(fallback.starts_with("**`e else f`** · *since 0.0.9*") && fallback.contains("Language reference: Operators"), "{fallback}");
    let declare = hover(&mut client, ":=");
    assert!(declare.starts_with("**`[mut|sync] x := e`**") && declare.contains("Language reference: "), "{declare}");
    // the keyword under the symbol of an impl block: both
    let r#impl = hover(&mut client, "impl Res");
    assert!(r#impl.starts_with("**`impl [Trait for] Type { .. }`**") && r#impl.contains("*impl*"), "{impl}");
    // a name keeps its own hover, also right after a sigil
    let p = client.hover(&main, text, "p =", 0).unwrap();
    assert!(p.starts_with("```oof\n#own u8 p") && !p.contains("owning raw pointer"), "{p}");
    client.shutdown();
}

/// D222: hover explains the operators on optionals: the fallback `else` and the chaining `?.`, `?->`.
#[test]
fn hover_explains_the_operators_on_optionals() {
    let main = uri(&workspace("hover_optionals").join("main.oof"));
    let text = "struct Bag([u32] items)\nimpl Bag {\n    pub usize .count() { this.items.len }\n    \
                pub [u32] into_items(Self self) { self.items }\n}\npub ?usize f(?usize k) {\n    ?Bag b = none\n    \
                n := b?.count() else k else return none\n    m := b?->into_items() else new [u32]\n    some(n +% m.len)\n}\n\
                u8 main() { 0 }\n";
    let mut client = Client::start();
    client.open(&main, text);
    assert!(client.diagnostics(&main).is_empty());
    let hover = |client: &mut Client, needle: &str| client.hover(&main, text, needle, 0).unwrap_or_default();
    let chain = hover(&mut client, "?.");
    assert!(chain.starts_with("**`e?.m`** · *since 0.0.9*") && chain.contains("Language reference: Operators"), "{chain}");
    assert!(chain.contains("a call that fails"), "{chain}");
    let consume = hover(&mut client, "?->");
    assert!(consume.starts_with("**`e?->f(..)`**") && consume.contains("moved out"), "{consume}");
    let fallback = hover(&mut client, "else");
    assert!(fallback.starts_with("**`e else f`**"), "{fallback}");
    let optional = hover(&mut client, "?usize");
    assert!(optional.starts_with("**`?T`**"), "{optional}");
    client.shutdown();
}

/// A typed declaration written with `:=` (`T x := e`) is the same as `T x = e`: no diagnostic, and hover shows the
/// declared type.
#[test]
fn hover_over_a_typed_walrus_declaration() {
    let main = uri(&workspace("hover_typed_walrus").join("main.oof"));
    let text = "u8 main() {\n    ?u32 n := some(4u32)\n    mut (u32, u1) t := (1, true)\n    t.0 = n else 0\n    0\n}\n";
    let mut client = Client::start();
    client.open(&main, text);
    assert!(client.diagnostics(&main).is_empty());
    let n = client.hover(&main, text, "n :=", 0).unwrap();
    assert!(n.contains("?u32 n") && n.contains("*local variable* in `main`"), "{n}");
    let t = client.hover(&main, text, "t :=", 0).unwrap();
    assert!(t.contains("mut (u32, u1) t"), "{t}");
    client.shutdown();
}

/// Hover over a library item shows its `///` doc comment, also when it has several lines (a function of `std.io`,
/// a method of text, a method, a constant and a function of a number type, a variant, an item whose comment is
/// above its attributes).
#[test]
fn hover_shows_the_doc_comments_of_library_items() {
    let main = uri(&workspace("hover_library").join("main.oof"));
    let text = "use std.io\nuse std.str\nuse std.num\n\nu8 main() {\n    mut line := new [char]\n    discard io::stdin().read_line(&mut line)\n    \
                io::println(line.trim())\n    io::println(1u8.try_add(2) else 0)\n    io::println(u8::MAX)\n    \
                n := u8::parse(\"x\") catch e {\n        if e == num::ParseErr::Empty { 1 } else { 2 }\n    }\n    n\n}\n";
    let mut client = Client::start();
    client.open(&main, text);
    client.diagnostics(&main);
    let read_line = client.hover(&main, text, "read_line", 0).unwrap();
    assert!(read_line.contains("u1 .read_line(&mut [char] line)"), "{read_line}");
    assert!(read_line.contains("Reads the next line of standard input"), "{read_line}");
    assert!(read_line.contains("nothing after the line is consumed"), "the second line of the comment: {read_line}");
    let trim = client.hover(&main, text, "trim", 0).unwrap();
    assert!(trim.contains("without leading and trailing white space"), "{trim}");
    let checked = client.hover(&main, text, "try_add", 0).unwrap();
    assert!(checked.contains("or `none` if the sum is out of range"), "{checked}");
    let max = client.hover(&main, text, "MAX", 0).unwrap();
    assert!(max.contains("The largest value of the type"), "{max}");
    let parse = client.hover(&main, text, "parse", 0).unwrap();
    assert!(parse.contains("The decimal number written in `text`"), "{parse}");
    let empty = client.hover(&main, text, "Empty", 0).unwrap();
    assert!(empty.contains("The text has no digit"), "{empty}");
    client.shutdown();
}

#[test]
fn definitions_and_references_span_the_modules_of_the_program() {
    let dir = workspace("navigation");
    let (main_path, util_path) = (dir.join("main.oof"), dir.join("util.oof"));
    let util_text = "pub u8 answer(u8 base) {\n    return base + 1\n}\n";
    std::fs::write(&util_path, util_text).unwrap();
    let (main, util) = (uri(&main_path), uri(&util_path));
    let text = "use .util\n\nu8 main() {\n    x := util::answer(1)\n    return util::answer(x)\n}\n";
    let mut client = Client::start();
    client.open(&main, text);
    let definition = client.request("textDocument/definition", at(&main, text, "answer", 1));
    assert_eq!(definition["uri"], json!(util), "{definition}");
    assert_eq!(definition["range"]["start"], position(util_text, "answer", 0), "{definition}");
    // a local
    let definition = client.request("textDocument/definition", at(&main, text, "x)", 0));
    assert_eq!(definition["range"]["start"], position(text, "x :=", 0), "{definition}");
    // the module of `util::`
    let definition = client.request("textDocument/definition", at(&main, text, "util::", 0));
    assert_eq!(definition["uri"], json!(util), "{definition}");

    let references = |client: &mut Client, include_declaration: bool| {
        let mut params = at(&main, text, "answer", 0);
        params["context"] = json!({ "includeDeclaration": include_declaration });
        let result = client.request("textDocument/references", params);
        let mut found: Vec<(String, Value)> =
            result.as_array().unwrap().iter().map(|l| (l["uri"].as_str().unwrap().to_string(), l["range"]["start"].clone())).collect();
        found.sort_by_key(|(uri, start)| (uri.clone(), start.to_string()));
        found
    };
    let uses = vec![(main.clone(), position(text, "answer", 0)), (main.clone(), position(text, "answer", 1))];
    assert_eq!(references(&mut client, false), uses);
    let mut with_declaration = uses.clone();
    with_declaration.push((util.clone(), position(util_text, "answer", 0)));
    assert_eq!(references(&mut client, true), with_declaration);
    client.shutdown();
}

/// The file of a `file://` URI.
fn path_of(uri: &Value) -> PathBuf {
    PathBuf::from(uri.as_str().unwrap().strip_prefix("file://").unwrap())
}

impl Client {
    /// The declaration found by go to definition at the `n`-th occurrence of `needle`, as its file, the contents
    /// of the file and the start of the range.
    fn definition_in_file(&mut self, uri: &str, text: &str, needle: &str, n: usize) -> (PathBuf, String, Value) {
        let definition = self.request("textDocument/definition", at(uri, text, needle, n));
        let file = path_of(&definition["uri"]);
        let contents = std::fs::read_to_string(&file).unwrap_or_else(|e| panic!("{definition}: {e}"));
        (file, contents, definition["range"]["start"].clone())
    }
}

/// Go to definition opens the copies of the library sources (std, sal, cix), which are analysed like the
/// program's own files once open, without diagnostics of their own.
#[test]
fn definitions_lead_into_the_library_sources() {
    let main = uri(&workspace("library_definitions").join("main.oof"));
    let text = "use std.time::{Duration, now}\nuse sal.time as clock\nuse cix.bits\n\n\
                u8 main() {\n    Duration d = Duration::from_secs(2)\n    _ms := d.as_millis()\n    _date := now()\n    \
                _mono := clock::monotonic_ns()\n    u32 seven = 7\n    _ones := bits::popcount(seven)\n    0\n}\n";
    let mut client = Client::start();
    client.open(&main, text);
    let library = |file: &str| std::fs::read_to_string(Path::new(env!("CARGO_MANIFEST_DIR")).join("../liboof").join(file)).unwrap();
    let cases = [
        ("now", 1, "std/time.oof", "now() {\n    ns", 0),
        ("Duration", 1, "std/time.oof", "Duration(pub", 0),
        ("as_millis", 0, "std/time.oof", "as_millis", 0),
        ("popcount", 0, "cix/bits.oof", "popcount", 0),
        ("monotonic_ns", 0, "sal/ports/posix/time.oof", "monotonic_ns", 0),
    ];
    for (needle, n, file, declaration, m) in cases {
        let (path, contents, start) = client.definition_in_file(&main, text, needle, n);
        assert!(path.ends_with(file), "{needle}: {}", path.display());
        assert_eq!(contents, library(file), "{needle}: the copy has the embedded contents");
        assert_eq!(start, position(&contents, declaration, m), "{needle}");
        assert!(std::fs::metadata(&path).unwrap().permissions().readonly(), "{needle}: the copy is read-only");
    }

    // the references with the declaration include the declaration in the library
    let mut params = at(&main, text, "now", 1);
    params["context"] = json!({ "includeDeclaration": true });
    let references = client.request("textDocument/references", params);
    let files: Vec<PathBuf> = references.as_array().unwrap().iter().map(|l| path_of(&l["uri"])).collect();
    assert!(files.iter().any(|f| f.ends_with("std/time.oof")), "{references}");

    // a second jump, from inside std: `Instant::now` calls `time::monotonic_ns` of sal
    let (path, std_text, _) = client.definition_in_file(&main, text, "now", 1);
    let std_time = format!("file://{}", path.display());
    client.open(&std_time, &std_text);
    let (sal, _, _) = client.definition_in_file(&std_time, &std_text, "monotonic_ns", 0);
    assert!(sal.ends_with("sal/ports/posix/time.oof"), "{}", sal.display());
    let hover = client.hover(&std_time, &std_text, "Duration", 2).unwrap();
    assert!(hover.contains("struct Duration"), "{hover}");
    let symbols = client.request("textDocument/documentSymbol", json!({ "textDocument": { "uri": std_time } }));
    let names: Vec<&str> = symbols.as_array().unwrap().iter().map(|s| s["name"].as_str().unwrap()).collect();
    assert!(names.contains(&"Duration") && names.contains(&"now"), "{names:?}");
    // the library file is not checked on its own and gets no diagnostics; the program's definitions still work
    client.change(&main, 2, text);
    loop {
        let message = client.receive();
        let params = &message["params"];
        if message["method"] == json!("textDocument/publishDiagnostics") {
            assert!(params["uri"] != json!(std_time) || params["diagnostics"] == json!([]), "{message}");
            if params["uri"] == json!(main) {
                break;
            }
        }
    }
    let (path, _, _) = client.definition_in_file(&main, text, "popcount", 0);
    assert!(path.ends_with("cix/bits.oof"), "{}", path.display());
    client.shutdown();
}

#[test]
fn document_symbols_are_nested() {
    let main = uri(&workspace("document_symbols").join("main.oof"));
    let text = "@copy enum Color(Red, Green)\n@copy struct C(u32 n)\nimpl C {\n    u32 .get() { this.n }\n}\nu8 main() { 0 }\n";
    let mut client = Client::start();
    client.open(&main, text);
    let symbols = client.request("textDocument/documentSymbol", json!({ "textDocument": { "uri": main } }));
    let outline = |s: &Value| -> String {
        let children: Vec<String> = s["children"].as_array().map(|cs| cs.iter().map(|c| c["name"].as_str().unwrap().to_string()).collect()).unwrap_or_default();
        format!("{}({})", s["name"].as_str().unwrap(), children.join(" "))
    };
    let names: Vec<String> = symbols.as_array().unwrap().iter().map(outline).collect();
    assert_eq!(names, vec!["Color(Red Green)", "C(n)", "impl C(get)", "main()"]);
    let get = &symbols[2]["children"][0];
    assert_eq!(get["kind"], json!(6), "method");
    assert_eq!(get["detail"], json!("u32 .get()"));
    assert_eq!(get["selectionRange"]["start"], position(text, "get", 0));
    client.shutdown();
}

/// A program with types declared inside structs, named with and without their struct.
const NESTED_TYPES: &str = "struct LexerErr(\n    /// What went wrong.\n    @copy\n    enum Kind(BAD, EOF) kind,\n    \
    usize at,\n)\nimpl LexerErr {\n    u1 .is_eof() { this.kind == Kind::EOF }\n}\nstruct Tree[T](struct Node(T value) root)\n\
    u8 main() {\n    err := LexerErr(Kind::BAD, 3)\n    LexerErr::Kind k = LexerErr::Kind::EOF\n    \
    match err.kind {\n        Kind::BAD => {}\n        EOF => {}\n    }\n    n := Tree[u32]::Node(1)\n    t := Tree(Node(2u8))\n    0\n}\n";

#[test]
fn types_declared_inside_a_struct_have_hover_definitions_and_an_outline() {
    let main = uri(&workspace("nested_types").join("main.oof"));
    let text = NESTED_TYPES;
    let mut client = Client::start();
    client.open(&main, text);
    assert!(no_errors(&client.diagnostics(&main)));
    // the declaration, the name inside the struct, where the type is expected, the whole path, and a pattern
    for n in 0..6 {
        let hover = client.hover(&main, text, "Kind", n).unwrap();
        assert!(hover.contains("@copy enum LexerErr::Kind(BAD, EOF)"), "{n}: {hover}");
        assert!(hover.contains("*enum* in `LexerErr`") && hover.contains("What went wrong."), "{n}: {hover}");
        let definition = client.request("textDocument/definition", at(&main, text, "Kind", n));
        assert_eq!(definition["range"]["start"], position(text, "Kind", 0), "{n}: {definition}");
    }
    let hover = client.hover(&main, text, "EOF", 1).unwrap();
    assert!(hover.contains("LexerErr::Kind::EOF = 1") && hover.contains("in `LexerErr::Kind`"), "{hover}");
    for n in 0..3 {
        let hover = client.hover(&main, text, "Node", n).unwrap();
        assert!(hover.contains("struct Tree[T]::Node(T value)"), "{n}: {hover}");
    }
    assert!(client.hover(&main, text, "n :=", 0).unwrap().contains("Tree[u32]::Node n"));

    let symbols = client.request("textDocument/documentSymbol", json!({ "textDocument": { "uri": main } }));
    let names = |symbols: &Value| -> Vec<String> {
        symbols.as_array().unwrap().iter().map(|s| s["name"].as_str().unwrap().to_string()).collect()
    };
    assert_eq!(names(&symbols), ["LexerErr", "impl LexerErr", "Tree", "main"]);
    assert_eq!(names(&symbols[0]["children"]), ["Kind", "kind", "at"]);
    assert_eq!(names(&symbols[0]["children"][0]["children"]), ["BAD", "EOF"]);
    client.shutdown();
}

#[test]
fn hover_names_the_traits_a_nested_type_gets_from_its_struct() {
    let main = uri(&workspace("nested_impls").join("main.oof"));
    let text = "@impl(Fmt, Eq)\nstruct Token(\n    @impl(Eq) enum Kind(NUMBER(u32), END) kind,\n)\nu8 main() { 0 }\n";
    let mut client = Client::start();
    client.open(&main, text);
    let hover = client.hover(&main, text, "Kind", 0).unwrap();
    assert!(hover.contains("*implements* `Fmt` (from the `@impl` of `Token`)"), "{hover}");
    client.shutdown();
}

/// The header of an impl may name a type that does not exist (yet), as while its name is being typed.
#[test]
fn an_impl_of_an_unknown_nested_type_is_reported() {
    let main = uri(&workspace("unknown_nested_type").join("main.oof"));
    let mut client = Client::start();
    client.open(&main, NESTED_TYPES);
    assert!(no_errors(&client.diagnostics(&main)));
    for (version, header) in (2..).zip(["impl LexerErr::Kin", "impl LexerErr::", "impl Tree[T]::Nod"]) {
        let text = format!("{NESTED_TYPES}{header} {{ u32 f() {{ 1 }} }}\n");
        client.change(&main, version, &text);
        assert!(!no_errors(&client.diagnostics(&main)), "{header}");
        assert!(client.hover(&main, &text, "Kind", 0).is_some(), "{header}");
    }
}

#[test]
fn completion_offers_the_types_declared_inside_a_struct() {
    let main = uri(&workspace("nested_completion").join("main.oof"));
    let text = NESTED_TYPES;
    let mut client = Client::start();
    client.open(&main, text);
    let mut labels = |needle: &str| -> Vec<String> {
        let items = client.completions_after(&main, text, needle, 0);
        items.iter().map(|i| i.split(": ").next().unwrap().to_string()).collect()
    };
    assert!(labels("LexerErr::").contains(&"Kind".to_string()));
    assert_eq!(labels("LexerErr::Kind::"), ["BAD", "EOF"]);
    assert_eq!(labels("Tree[u32]::"), ["Node"]);
    // without the struct: inside it, and where the type is expected
    assert_eq!(labels("== Kind::"), ["BAD", "EOF"]);
    assert_eq!(labels("LexerErr(Kind::"), ["BAD", "EOF"]);
    assert!(labels("this.kind == ").contains(&"Kind".to_string()));
    let outside = labels("err := ");
    assert!(outside.contains(&"LexerErr::Kind".to_string()) && !outside.contains(&"Kind".to_string()), "{outside:?}");
    client.shutdown();
}

#[test]
fn rename_changes_the_last_part_of_the_name_of_a_nested_type() {
    let dir = workspace("nested_rename");
    let (main_path, lexer_path) = (dir.join("main.oof"), dir.join("lexer.oof"));
    let lexer_text = "pub struct Err(@copy pub enum Kind(BAD, EOF) kind)\nimpl Err::Kind { pub u1 .bad() { *this == Kind::BAD } }\n";
    std::fs::write(&lexer_path, lexer_text).unwrap();
    let main = uri(&main_path);
    let text = "use .lexer::{ Err, Err::Kind }\nu8 main() {\n    e := Err(Kind::EOF)\n    Err::Kind k = e.kind\n    if k.bad() { 1 } else { 0 }\n}\n";
    let mut client = Client::start();
    client.open(&main, text);
    assert!(no_errors(&client.diagnostics(&main)));
    let mut rename = |needle: &str, new_name: &str| {
        let mut params = at(&main, text, needle, 0);
        params["newName"] = json!(new_name);
        let edit = client.request("textDocument/rename", params);
        edits(&edit).into_iter().map(|(uri, start, _)| (uri, start)).collect::<Vec<_>>()
    };
    let lexer = uri(&lexer_path);
    let expected = |needle: &str| -> Vec<(String, Value)> {
        let of = |uri: &String, text: &str| -> Vec<(String, Value)> {
            (0..text.matches(needle).count()).map(|n| (uri.clone(), position(text, needle, n))).collect()
        };
        [of(&lexer, lexer_text), of(&main, text)].concat()
    };
    assert_eq!(rename("Kind", "Reason"), expected("Kind"));
    assert_eq!(rename("Err", "LexerErr"), expected("Err"));
    client.shutdown();
}

#[test]
fn half_written_code_keeps_the_symbols_and_diagnostics_of_intact_functions() {
    let main = uri(&workspace("half_written").join("main.oof"));
    // `draw` is being written: its block is not closed and its last statement is incomplete
    let text = "@copy struct Point(i32 x, i32 y)\n\nu0 draw(Point p) {\n    if p.x > 0 {\n        q := p.\n\n\
                i32 sum(Point p) {\n    return p.x + true\n}\n\nu8 main() {\n    return sum(Point(1, 2)) as u8\n}\n";
    let mut client = Client::start();
    client.open(&main, text);
    let diagnostics = client.diagnostics(&main);
    let messages: Vec<&str> = diagnostics.iter().map(|d| d["message"].as_str().unwrap()).collect();
    assert!(messages.iter().any(|m| m.starts_with("expected `}` to close this block before the next item")), "{messages:#?}");
    // the type error of the intact function `sum` is reported despite the syntax errors in `draw`
    let mismatch = diagnostics.iter().find(|d| d["message"].as_str().unwrap().contains("mismatched operand types"));
    assert_eq!(mismatch.expect("the type error of `sum`")["range"]["start"]["line"], json!(7), "{diagnostics:#?}");
    let symbols = client.request("textDocument/documentSymbol", json!({ "textDocument": { "uri": main } }));
    let names: Vec<&str> = symbols.as_array().unwrap().iter().map(|s| s["name"].as_str().unwrap()).collect();
    assert_eq!(names, vec!["Point", "draw", "sum", "main"]);
    let definition = client.request("textDocument/definition", at(&main, text, "sum", 1));
    assert_eq!(definition["range"]["start"], position(text, "sum", 0));
    let hover = client.hover(&main, text, "p.x", 0).unwrap();
    assert!(hover.contains("Point p"), "{hover}");
    client.shutdown();
}

/// The first two functions are intact: a warning, a runtime check and inferred attributes.
const INTACT: &str = "u32 first([]u32 xs) { xs[0] }\nu32 unused_inside(u32 n) {\n    k := 3\n    n\n}\n";

/// While a function has an error, of the front end or of a later pass, the others keep their warnings, advice and
/// inferred attributes; the errors are published before them.
#[test]
fn errors_leave_the_advice_and_the_attributes_of_intact_functions() {
    let main = uri(&workspace("despite_errors").join("main.oof"));
    let mut client = Client::start();
    let broken = [
        ("u32 broken(u32 n) { if n > 3 { } }", "missing return value"),
        ("usize broken([u32] xs) { ys := xs\n ys.len + xs.len }", "use of moved value"),
        ("@nopanic\nu32 broken([]u32 ys) { ys[0] }", "this may panic, but `broken` is declared `@nopanic`"),
    ];
    for (version, (broken, error)) in broken.iter().enumerate() {
        let text = format!("{INTACT}{broken}\nu8 main() {{ 0 }}\n");
        match version {
            0 => client.open(&main, &text),
            _ => client.change(&main, version as i32 + 1, &text),
        }
        let has = |found: &[Value], message: &str| found.iter().any(|d| d["message"].as_str().unwrap().contains(message));
        let errors = client.diagnostics(&main);
        assert!(has(&errors, error) && !has(&errors, "runtime check"), "the errors come first: {errors:#?}");
        let all = client.diagnostics(&main);
        for message in [error, "the variable `k` is never used", "runtime check B0001 in `first`"] {
            assert!(has(&all, message), "{message}: {all:#?}");
        }
        let lenses = client.code_lenses(&main);
        assert!(lens_titles(&lenses, 0).contains(&"inferred: @pure".to_string()), "{lenses:#?}");
    }
    client.shutdown();
}

/// The code actions at the start of the document `uri`.
fn first_line_actions(client: &mut Client, uri: &str) -> Vec<Value> {
    let range = json!({ "start": { "line": 0, "character": 0 }, "end": { "line": 0, "character": 0 } });
    let params = json!({ "textDocument": { "uri": uri }, "range": range, "context": { "diagnostics": [] } });
    client.request("textDocument/codeAction", params).as_array().unwrap().clone()
}

#[test]
fn fixes_of_diagnostics_are_quick_fixes() {
    let main = uri(&workspace("code_actions").join("main.oof"));
    let text = "class Node(i32 v)\nstatic u32 N = 1\nu8 main() { 0 }\n";
    let mut client = Client::start();
    assert_eq!(client.capabilities["codeActionProvider"]["codeActionKinds"], json!(["quickfix"]));
    client.open(&main, text);
    assert_eq!(client.diagnostics(&main).len(), 2);
    let actions = first_line_actions(&mut client, &main);
    let titles: Vec<&str> = actions.iter().map(|a| a["title"].as_str().unwrap()).collect();
    assert_eq!(
        titles,
        vec!["Replace `class` by `struct`", "Replace `class` by `struct` and add `@linear` if values must be destroyed explicitly"]
    );
    assert_eq!(actions[0]["kind"], json!("quickfix"));
    assert_eq!(actions[0]["isPreferred"], json!(true));
    assert!(actions[0]["diagnostics"][0]["message"].as_str().unwrap().starts_with("`class` is gone"));
    let edits = &actions[1]["edit"]["changes"][&main];
    assert_eq!((edits[0]["newText"].clone(), edits[1]["newText"].clone()), (json!("@linear\n"), json!("struct")));
    // the second line: remove `static`
    let range = json!({ "start": { "line": 1, "character": 3 }, "end": { "line": 1, "character": 3 } });
    let params = json!({ "textDocument": { "uri": main }, "range": range, "context": { "diagnostics": [] } });
    let actions = client.request("textDocument/codeAction", params);
    assert_eq!(actions[0]["title"], json!("Remove `static`"));
    let edit = &actions[0]["edit"]["changes"][&main][0];
    assert_eq!((edit["range"]["end"]["character"].clone(), edit["newText"].clone()), (json!(7), json!("")));
    client.shutdown();
}

/// A whole array passed where a mutable slice is expected offers to link to it with `&mut` (D-2026-12-22q).
#[test]
fn a_whole_array_passed_as_a_mutable_slice_offers_the_link() {
    let main = uri(&workspace("whole_slice").join("main.oof"));
    let text = "u0 zero([]mut u32 xs) { }\nu8 main() {\n    mut [u32; 2] week = [1, 2]\n    zero(week)\n    0\n}\n";
    let mut client = Client::start();
    client.open(&main, text);
    let range = json!({ "start": { "line": 3, "character": 10 }, "end": { "line": 3, "character": 10 } });
    let params = json!({ "textDocument": { "uri": main }, "range": range, "context": { "diagnostics": [] } });
    let actions = client.request("textDocument/codeAction", params);
    assert_eq!(actions[0]["title"], json!("Write `&mut week`"));
    let edit = &actions[0]["edit"]["changes"][&main][0];
    assert_eq!((edit["range"]["start"]["character"].clone(), edit["newText"].clone()), (json!(9), json!("&mut week")));
    client.shutdown();
}

/// A runtime check that strict mode forbids offers to write it as an `assume` before the operation (D104).
#[test]
fn strict_mode_errors_offer_to_insert_an_assume() {
    let main = uri(&workspace("strict_assume").join("main.oof"));
    // `f` may be any function of its type (memory reinterpreted by `cast` may hold one), so the wait of `add_one`
    // under the lock in `main` is not definite: a check that strict mode forbids
    let text = "sync i64 total = 0\n@strict(memory)\nu0 add_one() {\n    lock total as mut t { t += 1 }\n}\n\
                extern \"C\" { #mut u8 malloc(usize n) }\n@copy struct Cb(fn u0 () f)\n\
                u0 cast() { p := unsafe malloc(8) as #mut Cb\n g := unsafe (*p).f\n g() }\n\
                u0 apply(fn u0 () f) { f() }\n\
                u8 main() {\n    sync i64 other = 0\n    lock other as mut o { apply(add_one) }\n    0\n}\n";
    let mut client = Client::start();
    client.open(&main, text);
    let diagnostics = client.diagnostics(&main);
    assert!(diagnostics.iter().any(|d| d["message"].as_str().unwrap().starts_with("strict mode forbids")), "{diagnostics:?}");
    let at = position(text, "lock total", 0);
    let params = json!({ "textDocument": { "uri": main }, "range": { "start": at, "end": at }, "context": { "diagnostics": [] } });
    let actions = client.request("textDocument/codeAction", params);
    let title = "Check it at run time where the program knows it holds: insert `assume unlocked`";
    assert_eq!(actions[0]["title"], json!(title), "{actions:?}");
    let edit = &actions[0]["edit"]["changes"][&main][0];
    assert_eq!(edit["newText"], json!("assume unlocked\n    "));
    assert_eq!(edit["range"]["start"], at);
    client.shutdown();
}

/// A bounds check that `@strict(bounds)` forbids offers both ways out: the precondition (preferred) and the `assume`
/// in front of the statement.
#[test]
fn strict_bounds_errors_offer_a_precondition_and_an_assume() {
    let main = uri(&workspace("strict_bounds").join("main.oof"));
    let text = "@strict(bounds)\nu32 at([]u32 xs, usize i) {\n    u32 x = xs[i]\n    x\n}\nu8 main() { at(&[1u32], 0) as u8 }\n";
    let mut client = Client::start();
    client.open(&main, text);
    let diagnostics = client.diagnostics(&main);
    let start = "strict mode forbids the runtime bounds check B0001 in `at`";
    assert!(diagnostics.iter().any(|d| d["message"].as_str().unwrap().starts_with(start)), "{diagnostics:?}");
    let at = position(text, "xs[i]", 0);
    let params = json!({ "textDocument": { "uri": main }, "range": { "start": at, "end": at }, "context": { "diagnostics": [] } });
    let actions = client.request("textDocument/codeAction", params);
    assert_eq!(actions[0]["title"], json!("Add the precondition `i < xs.len`"), "{actions:?}");
    let title = "Check it at run time where the program knows it holds: insert `assume i < xs.len`";
    assert_eq!(actions[1]["title"], json!(title), "{actions:?}");
    let edit = &actions[1]["edit"]["changes"][&main][0];
    assert_eq!(edit["newText"], json!("assume i < xs.len\n    "));
    assert_eq!(edit["range"]["start"], position(text, "u32 x =", 0));
    client.shutdown();
}

/// A bounds check whose index is a parameter offers the precondition that proves it as a quick fix.
#[test]
fn residual_bounds_checks_offer_their_precondition() {
    let main = uri(&workspace("bounds_precondition").join("main.oof"));
    let text = "i64 pick([]i64 a, usize i) {\n    a[i]\n}\nu8 main() {\n    a := [1 as i64, 2]\n    pick(a[..], 1) as u8\n}\n";
    let mut client = Client::start();
    client.open(&main, text);
    // the remaining runtime checks are known once the diagnostics are published
    let diagnostics = client.diagnostics(&main);
    assert_eq!(diagnostics.len(), 1, "{diagnostics:#?}");
    let at = position(text, "a[i]", 0);
    let params = json!({ "textDocument": { "uri": main }, "range": { "start": at, "end": at }, "context": { "diagnostics": [] } });
    let actions = client.request("textDocument/codeAction", params);
    assert_eq!(actions[0]["title"], json!("Add the precondition `i < a.len`"), "{actions:?}");
    let edit = &actions[0]["edit"]["changes"][&main][0];
    assert_eq!(edit["newText"], json!(": i < a.len"));
    let end_of_i = json!({ "line": 0, "character": 25 });
    assert_eq!((edit["range"]["start"].clone(), edit["range"]["end"].clone()), (end_of_i.clone(), end_of_i));
    client.shutdown();
}

/// The semantic tokens of the document `uri` as `(text, type, modifiers)`, decoded with the legend of the server.
fn semantic_tokens(client: &mut Client, uri: &str, text: &str) -> Vec<(String, String, Vec<String>)> {
    let legend = client.capabilities["semanticTokensProvider"]["legend"].clone();
    let name = |list: &str, i: u64| legend[list][i as usize].as_str().unwrap().to_string();
    let result = client.request("textDocument/semanticTokens/full", json!({ "textDocument": { "uri": uri } }));
    let data: Vec<u64> = result["data"].as_array().unwrap().iter().map(|n| n.as_u64().unwrap()).collect();
    let lines: Vec<&str> = text.lines().collect();
    let (mut line, mut start) = (0, 0);
    let mut out = Vec::new();
    for t in data.chunks(5) {
        line += t[0] as usize;
        start = if t[0] == 0 { start + t[1] as usize } else { t[1] as usize };
        let token = lines[line][start..start + t[2] as usize].to_string();
        let modifiers = (0..3).filter(|bit| t[4] & (1 << bit) != 0).map(|bit| name("tokenModifiers", bit)).collect();
        out.push((token, name("tokenTypes", t[3]), modifiers));
    }
    out
}

/// `override` has a token type of its own, so that a theme can colour it like `pub`.
#[test]
fn semantic_tokens_of_override() {
    let main = uri(&workspace("semantic_tokens_override").join("main.oof"));
    let text = "trait Shape {\n    u8 .sides(&Self this) { 0 }\n}\nstruct Line(u8 n)\nimpl Shape for Line {\n    \
                override u8 .sides(&Self this) { this.n }\n}\nu8 main() { Line(0).sides() }\n";
    let mut client = Client::start();
    client.open(&main, text);
    let tokens = semantic_tokens(&mut client, &main, text);
    let types: Vec<&str> = tokens.iter().filter(|(t, ..)| t == "override").map(|(_, ty, _)| ty.as_str()).collect();
    assert_eq!(types, ["overrideModifier"], "{tokens:?}");
}

#[test]
fn semantic_tokens_tell_types_from_values() {
    let main = uri(&workspace("semantic_tokens").join("main.oof"));
    let text = "@copy struct Point(i32 x, i32 y)\n@impl(Clone) @linear struct Cell[T](T value)\nT first[T](T a) { a }\n\
                pub u8 main() {\n    mut p := Point(1, 2)\n    p.x = first[i32](3)\n    o := none\n    b := true\n    return 0\n}\n";
    let mut client = Client::start();
    client.open(&main, text);
    let tokens = semantic_tokens(&mut client, &main, text);
    let find = |text: &str, n: usize| -> (String, Vec<String>) {
        let found = tokens.iter().filter(|(t, _, _)| t == text).nth(n);
        let (_, ty, modifiers) = found.unwrap_or_else(|| panic!("no token `{text}` {n} in {tokens:?}"));
        (ty.clone(), modifiers.clone())
    };
    let strings = |xs: &[&str]| xs.iter().map(|x| x.to_string()).collect::<Vec<_>>();
    // keywords other than control flow have token types of their own, mapped to the grammar's scopes by the extension
    assert_eq!(find("@copy", 0), ("attribute".into(), vec![]));
    assert_eq!(find("@linear", 0), ("attribute".into(), vec![]));
    assert_eq!(find("pub", 0), ("visibilityModifier".into(), vec![]));
    assert_eq!(find("struct", 0), ("declarationKeyword".into(), vec![]));
    assert_eq!(find("mut", 0), ("modifierKeyword".into(), vec![]));
    assert_eq!(find("none", 0), ("variantKeyword".into(), vec![]));
    assert_eq!(find("true", 0), ("constantKeyword".into(), vec![]));
    assert_eq!(find("Point", 0), ("struct".into(), strings(&["declaration"])));
    assert_eq!(find("i32", 0), ("type".into(), strings(&["defaultLibrary"])));
    assert_eq!(find("x", 0), ("property".into(), strings(&["declaration"])));
    assert_eq!(find("@impl(Clone)", 0), ("attribute".into(), vec![]));
    assert_eq!(find("T", 0).0, "typeParameter");
    assert_eq!(find("T", 3), ("typeParameter".into(), strings(&["declaration"])));
    assert_eq!(find("first", 1), ("function".into(), vec![]));
    assert_eq!(find("a", 1), ("parameter".into(), vec![]));
    assert_eq!(find("p", 0), ("variable".into(), strings(&["declaration", "mutable"])));
    assert_eq!(find("p", 1), ("variable".into(), strings(&["mutable"])));
    assert_eq!(find("Point", 1), ("struct".into(), vec![]));
    // the type argument of `first[i32]` is a type, the field of `p.x` a property
    assert_eq!(find("i32", 2), ("type".into(), strings(&["defaultLibrary"])));
    assert_eq!(find("x", 1), ("property".into(), vec![]));
    assert_eq!(find("return", 0), ("keyword".into(), vec![]));
    client.shutdown();
}

/// The names of a declaration that its conditions use are references, but keep the colour of the grammar: they have no
/// semantic token. Constants in the condition of a parameter have one.
#[test]
fn semantic_tokens_leave_out_the_names_of_conditions() {
    let main = uri(&workspace("semantic_tokens_conditions").join("main.oof"));
    let text = "u32 MIN = 1\nstruct Span(u32 lo, u32 hi: hi >= lo)\n\
                u32 foo(u32 x: x > MIN, Span s: s.lo < x) ensure foo >= 1 { x }\n\
                u8 main() {\n    u32 n: n > 0 = foo(2, Span(0, 1))\n    discard n\n    0\n}\n";
    let mut client = Client::start();
    client.open(&main, text);
    let tokens = semantic_tokens(&mut client, &main, text);
    let types = |name: &str| -> Vec<&str> {
        tokens.iter().filter(|(t, ..)| t == name).map(|(_, ty, _)| ty.as_str()).collect()
    };
    assert_eq!(types("foo"), ["function", "function"], "the declaration and the call: {tokens:?}");
    assert_eq!(types("x"), ["parameter", "parameter"], "the declaration and the use in the body: {tokens:?}");
    assert_eq!(types("n"), ["variable", "variable"], "{tokens:?}");
    assert_eq!((types("lo"), types("hi")), (vec!["property"], vec!["property"]), "{tokens:?}");
    assert_eq!(types("MIN"), ["variable", "variable"], "{tokens:?}");
    client.shutdown();
}

/// The variant that `oof::B(3)` builds has a hover, but keeps the colour of the grammar; `oof::A` has a token.
#[test]
fn semantic_tokens_leave_out_the_variant_of_an_error_with_values() {
    let main = uri(&workspace("semantic_tokens_oof").join("main.oof"));
    let text = "@copy enum E(A, B(u32 n))\nu32 risky(u32 x) !E { if x == 0 { oof::A }\n oof::B(3) }\n\
                u8 main() { discard risky(1) catch 0\n 0 }\n";
    let mut client = Client::start();
    client.open(&main, text);
    let tokens = semantic_tokens(&mut client, &main, text);
    let count = |name: &str| tokens.iter().filter(|(t, ty, _)| t == name && ty == "enumMember").count();
    assert_eq!((count("A"), count("B")), (2, 1), "`B` has a token only at its declaration: {tokens:?}");
    client.shutdown();
}

/// D232: `spawn` is coloured as a keyword where it spawns (after `thread::` and `.`, before a block or a call), and
/// as a name elsewhere.
#[test]
fn semantic_tokens_colour_spawn_where_it_spawns() {
    let main = uri(&workspace("semantic_tokens_spawn").join("main.oof"));
    let text = "use std.thread\nu0 spawn() {}\nu8 main() {\n    tp := thread::Pool(2)\n    f := thread::spawn { 1 }\n    \
                g := tp.spawn spawn()\n    discard f->join() + g->join()\n    0\n}\n";
    let mut client = Client::start();
    client.open(&main, text);
    let tokens = semantic_tokens(&mut client, &main, text);
    let kinds =
        |word: &str| tokens.iter().filter(|(t, _, _)| t == word).map(|(_, ty, _)| ty.clone()).collect::<Vec<_>>();
    assert_eq!(kinds("spawn"), vec!["function", "keyword", "keyword", "function"], "{tokens:?}");
    client.shutdown();
}

#[test]
fn semantic_tokens_colour_as_own_and_unsafe_and_f_string_holes() {
    let main = uri(&workspace("semantic_tokens_0_0_7").join("main.oof"));
    let text = "use std.io\nu8 main() {\n    x := 5\n    #own u8 p = unsafe (&x as #u8) as #own u8\n    \
                io::println(f\"{x as u8} {x}\")\n    ignore(p)\n    discard x\n    \
                io::println(f\"{\"}\"} {u32::parse(\\\"7\\\")!! as i32 + x} {u32::parse(\"{\")!! as i32 + x}\")\n    0\n}\n";
    let mut client = Client::start();
    client.open(&main, text);
    let tokens = semantic_tokens(&mut client, &main, text);
    let kinds =
        |word: &str| tokens.iter().filter(|(t, _, _)| t == word).map(|(_, ty, _)| ty.clone()).collect::<Vec<_>>();
    // `as` and `own` like `mut`, `unsafe` like control flow (D126); the `as` in the f-string's holes too, also
    // after string literals in the hole (with plain or escaped quotes)
    assert_eq!(kinds("as"), vec!["modifierKeyword"; 5], "{tokens:?}");
    assert_eq!(kinds("own"), vec!["modifierKeyword"; 2], "{tokens:?}");
    assert_eq!(kinds("unsafe"), vec!["keyword"], "{tokens:?}");
    // `discard` has the colour of control flow too
    assert_eq!(kinds("discard"), vec!["keyword"], "{tokens:?}");
    // names in the holes are classified like everywhere else
    assert_eq!(kinds("x").len(), 7, "{tokens:?}");
    assert!(kinds("x").iter().all(|k| k == "variable"), "{tokens:?}");
    let text = "use std.io\nu8 main() {\n    for i in 0 .. 3usize {\n        io::println(f\"factorial({i})\")\n    }\n    0\n}\n";
    client.change(&main, 2, text);
    let tokens = semantic_tokens(&mut client, &main, text);
    let hole: Vec<_> = tokens.iter().filter(|(t, _, _)| t == "i").map(|(_, ty, _)| ty.as_str()).collect();
    assert_eq!(hole, ["variable", "variable"], "{tokens:?}");
    client.shutdown();
}

/// An attribute is one token of the type `attribute`, with its name (also the keyword `impl`) and its arguments.
#[test]
fn semantic_tokens_colour_attributes_as_one_token() {
    let main = uri(&workspace("semantic_tokens_attributes").join("main.oof"));
    let text = "@impl(Clone, Fmt) @implicit_discardable\nstruct Tag(i32 id)\n@impl(\n    Clone)\nstruct Other(i32 id)\n\
                u8 main() { 0 }\n";
    let mut client = Client::start();
    client.open(&main, text);
    let tokens = semantic_tokens(&mut client, &main, text);
    let ty = |word: &str| tokens.iter().find(|(t, _, _)| t == word).map(|(_, ty, _)| ty.clone());
    assert_eq!(ty("@impl(Clone, Fmt)").as_deref(), Some("attribute"), "{tokens:?}");
    assert_eq!(ty("@implicit_discardable").as_deref(), Some("attribute"), "{tokens:?}");
    // arguments on another line: the name alone (a token cannot span lines)
    assert_eq!(ty("@impl").as_deref(), Some("attribute"), "{tokens:?}");
    assert!(ty("impl").is_none() && ty("Fmt").is_none(), "{tokens:?}");
    client.shutdown();
}

#[test]
fn completion_works_in_the_holes_of_f_strings() {
    let main = uri(&workspace("completion_fstrings").join("main.oof"));
    let mut client = Client::start();
    let text = "use std.io\n@copy struct Point(i32 x, i32 y)\nu8 main() {\n    p := Point(1, 2)\n    \
                io::println(f\"at {p.}\")\n    0\n}\n";
    client.open(&main, text);
    let items = client.completions_after(&main, text, "{p.", 0);
    assert!(items.iter().any(|i| i.starts_with("x")) && items.iter().any(|i| i.starts_with("y")), "{items:#?}");
    client.shutdown();
}

/// In a text, `p.` and words are no code; behind a text over several lines, its methods are offered.
#[test]
fn completion_is_off_in_texts() {
    let main = uri(&workspace("completion_texts").join("main.oof"));
    let mut client = Client::start();
    let text = "use std.io\n@copy struct Point(i32 x, i32 y)\nu8 main() {\n    p := Point(1, 2)\n    \
                io::println(\"one p.\")\n    io::println(\"\"\"\n        two p.\n        wh\n        \"\"\")\n    \
                io::println(f\"\"\"\n        three {p.}\n        \"\"\")\n    \
                n := \"\"\"\n        four\n        \"\"\".\n    0\n}\n";
    client.open(&main, text);
    for in_text in ["one p.", "two p.", "wh"] {
        let items = client.completions_after(&main, text, in_text, 0);
        assert!(items.is_empty(), "{in_text}: {items:#?}");
    }
    let items = client.completions_after(&main, text, "three {p.", 0);
    assert!(items.iter().any(|i| i.starts_with("x")) && items.iter().any(|i| i.starts_with("y")), "{items:#?}");
    let items = client.completions_after(&main, text, "\"\"\".", 0);
    assert!(items.iter().any(|i| i.starts_with("len")), "{items:#?}");
    client.shutdown();
}

/// D222: after `?.` completion offers the members of the payload.
#[test]
fn completion_after_optional_chaining() {
    let main = uri(&workspace("completion_optional_chain").join("main.oof"));
    let mut client = Client::start();
    let text = "@copy struct Point(i32 x, i32 y)\nu8 main() {\n    ?Point o = some(Point(1, 2))\n    n := o?.\n    0\n}\n";
    client.open(&main, text);
    let items = client.completions_after(&main, text, "o?.", 0);
    assert!(items.iter().any(|i| i.starts_with("x")) && items.iter().any(|i| i.starts_with("y")), "{items:#?}");
    // also after a call that can fail
    let text = "@copy enum E(A)\n@copy struct Point(i32 x, i32 y)\nPoint find() !E { Point(1, 2) }\nu8 main() {\n    \
                n := find()?.\n    0\n}\n";
    client.change(&main, 2, text);
    let items = client.completions_after(&main, text, "find()?.", 0);
    assert!(items.iter().any(|i| i.starts_with("x")) && items.iter().any(|i| i.starts_with("y")), "{items:#?}");
    client.shutdown();
}

/// D225: after `.`, the members of the iterator traits a type implements are offered, for a collection of liboof
/// and for an iterator of the program's own.
#[test]
fn completion_offers_the_iterator_methods() {
    let main = uri(&workspace("completion_iterators").join("main.oof"));
    let mut client = Client::start();
    let text = "use std.collections::{ Map }
struct Counter(u32 n)
                impl Iterator[u32] for Counter {
    ?u32 mut.next() { none }
}
                u8 main() {
    mut Map[u32, u32] m = [(1, 2)]
    m.
    mut c := Counter(0)
    c.
    0
}
";
    client.open(&main, text);
    let items = client.completions_after(&main, text, "m.", 0);
    for member in ["iter: Iterator[T] .iter()", "iter_mut: Iterator[T] mut.iter_mut()", "len: usize .len()"] {
        assert!(items.iter().any(|i| i == member), "{member}: {items:#?}");
    }
    let items = client.completions_after(&main, text, "c.", 0);
    assert!(items.iter().any(|i| i == "next: ?T mut.next()"), "{items:#?}");
    client.shutdown();
}

impl Client {
    /// The completion items at the end of the `n`-th occurrence of `needle` in the document `uri` with contents
    /// `text`, as `label: detail`.
    fn completions_after(&mut self, uri: &str, text: &str, needle: &str, n: usize) -> Vec<String> {
        let offset = text.match_indices(needle).nth(n).unwrap().0 + needle.len();
        let line = text[..offset].matches('\n').count();
        let character = text[..offset].rsplit('\n').next().unwrap().encode_utf16().count();
        let params = json!({ "textDocument": { "uri": uri }, "position": { "line": line, "character": character } });
        let result = self.request("textDocument/completion", params);
        let items = result.as_array().unwrap();
        items.iter().map(|i| format!("{}: {}", i["label"].as_str().unwrap(), i["detail"].as_str().unwrap_or(""))).collect()
    }
}

const COMPLETION_PROGRAM: &str = "/// A point on the grid.\n@copy struct Point(i32 x, i32 y)\nimpl Point {\n    \
    i32 .sum() { this.x + this.y }\n    Point origin() { Point(0, 0) }\n}\n@copy enum Color(Red, Green)\n\
    i32 twice(i32 n) { n * 2 }\n\nu8 main() {\n    p := Point(1, 2)\n    for k in [1, 2] {\n        inner := k\n    }\n";

#[test]
fn completion_offers_the_names_in_scope() {
    let main = uri(&workspace("completion_scope").join("main.oof"));
    let text = format!("{COMPLETION_PROGRAM}    tw\n");
    let mut client = Client::start();
    client.open(&main, &text);
    let items = client.completions_after(&main, &text, "    tw", 0);
    assert!(items.contains(&"p: Point p".to_string()), "{items:#?}");
    assert!(items.contains(&"twice: i32 twice(i32 n)".to_string()), "{items:#?}");
    assert!(items.contains(&"Point: @copy struct Point(i32 x, i32 y)".to_string()), "{items:#?}");
    assert!(items.contains(&"return: keyword".to_string()) && items.contains(&"u32: primitive type".to_string()));
    // the prelude
    assert!(items.iter().any(|i| i.starts_with("swap: ")), "{items:#?}");
    // locals of a block that ended, of other functions and of later statements are not in scope
    for hidden in ["inner", "k", "n"] {
        assert!(!items.iter().any(|i| i.starts_with(&format!("{hidden}: "))), "{hidden}: {items:#?}");
    }
    // inside the loop, its binding and the earlier locals are
    let items = client.completions_after(&main, &text, "inner := ", 0);
    assert!(items.contains(&"k: i32 k".to_string()) && items.contains(&"p: Point p".to_string()), "{items:#?}");
    assert!(!items.contains(&"return: keyword".to_string()), "no statement keywords inside an expression");
    // at the top level: item keywords
    let text = format!("{COMPLETION_PROGRAM}}}\nst\n");
    client.change(&main, 2, &text);
    let items = client.completions_after(&main, &text, "}\nst", 0);
    assert!(items.contains(&"struct: keyword".to_string()), "{items:#?}");
    assert!(!items.contains(&"copy: keyword".to_string()), "`@copy` is an attribute (D146): {items:#?}");
    client.shutdown();
}

#[test]
fn completion_offers_members_and_path_items_in_half_written_code() {
    let main = uri(&workspace("completion_members").join("main.oof"));
    let mut client = Client::start();
    let text = format!("{COMPLETION_PROGRAM}    q := p.\n}}\n");
    client.open(&main, &text);
    let items = client.completions_after(&main, &text, "p.", 0);
    // a copy type implements `Clone`
    let members = vec!["x: i32 x", "y: i32 y", "sum: i32 .sum()", "clone: Self .clone()"];
    assert_eq!(items, members);
    // a receiver that is not a name
    let text = format!("{COMPLETION_PROGRAM}    q := Point::origin().\n    return 0\n}}\n");
    client.change(&main, 2, &text);
    assert_eq!(client.completions_after(&main, &text, "origin().", 0), members);
    // paths
    let text = format!("{COMPLETION_PROGRAM}    c := Color::\n}}\n");
    client.change(&main, 3, &text);
    assert_eq!(client.completions_after(&main, &text, "Color::", 0), vec!["Red: Color::Red = 0", "Green: Color::Green = 1"]);
    let text = format!("{COMPLETION_PROGRAM}    o := Point::or\n}}\n");
    client.change(&main, 4, &text);
    assert_eq!(client.completions_after(&main, &text, "Point::or", 0), vec!["origin: Point origin()"]);
    client.shutdown();
}

/// D202: after `.`, the methods the standard library declares for built-in types are offered (numbers, text, the
/// slice methods of arrays and growable arrays), and those of an `ext` type with the ones it inherits.
#[test]
fn completion_offers_the_methods_of_built_in_and_ext_types() {
    let main = uri(&workspace("completion_builtin").join("main.oof"));
    let mut client = Client::start();
    let program = "use std.num\nuse std.str\nuse std.array\nuse std.fs::{ Path }\n\
                   u8 main() {\n    x := 5u32\n    mut [i32; 3] a = [3, 1, 2]\n    Path p = \"a/b\"\n";
    let labels = |client: &mut Client, text: &str, needle: &str| -> Vec<String> {
        let items = client.completions_after(&main, text, needle, 0);
        items.iter().map(|i| i.split(": ").next().unwrap().to_string()).collect()
    };
    let text = format!("{program}    y := x.\n}}\n");
    client.open(&main, &text);
    let items = labels(&mut client, &text, "x.");
    assert!(items.contains(&"try_add".to_string()) && !items.contains(&"trim".to_string()), "{items:?}");
    let text = format!("{program}    a.\n}}\n");
    client.change(&main, 2, &text);
    let items = labels(&mut client, &text, "a.");
    assert!(items.contains(&"len".to_string()) && items.contains(&"sort".to_string()), "{items:?}");
    assert!(items.contains(&"index_of".to_string()) && !items.contains(&"try_add".to_string()), "{items:?}");
    for method in ["min", "max", "any", "all", "find", "position", "count", "map", "filter"] {
        assert!(items.contains(&method.to_string()), "{method}: {items:?}");
    }
    let text = format!("{program}    p.\n}}\n");
    client.change(&main, 3, &text);
    let items = labels(&mut client, &text, "p.");
    assert!(items.contains(&"parent".to_string()) && items.contains(&"read_dir".to_string()), "{items:?}");
    assert!(items.contains(&"trim".to_string()), "inherited from `[]char`: {items:?}");
    client.shutdown();
}

/// D208: the methods of the blanket impl `impl T: Ord + Copy` are offered for numbers and for copy structs that
/// implement `Ord`, not for other structs.
#[test]
fn completion_offers_the_methods_of_blanket_impls() {
    let main = uri(&workspace("completion_blanket").join("main.oof"));
    let mut client = Client::start();
    let program = "@copy\nstruct V(u32 n)\nimpl Eq for V { u1 .eq(&V o) { this.n == o.n } }\n\
                   impl Ord for V { Ordering .cmp(&V o) { this.n.cmp(&o.n) } }\n@copy\nstruct P(u32 n)\n\
                   u8 main() {\n    x := 5u32\n    v := V(1)\n    p := P(2)\n";
    let labels = |client: &mut Client, text: &str, needle: &str| -> Vec<String> {
        let items = client.completions_after(&main, text, needle, 0);
        items.iter().map(|i| i.split(": ").next().unwrap().to_string()).collect()
    };
    let text = format!("{program}    y := x.\n}}\n");
    client.open(&main, &text);
    let items = labels(&mut client, &text, "x.");
    assert!(items.contains(&"max".to_string()) && items.contains(&"clamp".to_string()), "{items:?}");
    let text = format!("{program}    w := v.\n}}\n");
    client.change(&main, 2, &text);
    let items = labels(&mut client, &text, "v.");
    assert!(items.contains(&"min".to_string()) && items.contains(&"cmp".to_string()), "{items:?}");
    let text = format!("{program}    q := p.\n}}\n");
    client.change(&main, 3, &text);
    let items = labels(&mut client, &text, "p.");
    assert!(!items.contains(&"max".to_string()), "`P` does not implement `Ord`: {items:?}");
    client.shutdown();
}

/// D232: the contextual keyword `spawn` is offered after `thread::` (with the module's items) and after an executor.
#[test]
fn completion_offers_spawn_after_thread_and_executors() {
    let main = uri(&workspace("completion_spawn").join("main.oof"));
    let mut client = Client::start();
    let program = "use std.thread\nu8 main() {\n    tp := thread::Pool(2)\n";
    let labels = |client: &mut Client, text: &str, needle: &str| -> Vec<String> {
        let items = client.completions_after(&main, text, needle, 0);
        items.iter().map(|i| i.split(": ").next().unwrap().to_string()).collect()
    };
    let text = format!("{program}    f := thread::\n}}\n");
    client.open(&main, &text);
    let items = labels(&mut client, &text, "thread::");
    assert!(items.contains(&"spawn".to_string()) && items.contains(&"Pool".to_string()), "{items:?}");
    let text = format!("{program}    f := tp.\n}}\n");
    client.change(&main, 2, &text);
    let items = labels(&mut client, &text, "tp.");
    assert!(items.contains(&"spawn".to_string()) && !items.contains(&"handle".to_string()), "{items:?}");
    client.shutdown();
}

/// After `.`, every method a call accepts is offered, found with the type checker's own method lookup: the methods of
/// the standard library and of the traits implemented (`to_str` of `Fmt`, `clone`, `cmp`), on literals as well as
/// on values of every kind of type, also where the statement being written is cut short.
#[test]
fn completion_offers_every_method_of_every_receiver() {
    let main = uri(&workspace("completion_receivers").join("main.oof"));
    let mut client = Client::start();
    let program = "use std.fs::{ Path }\nuse std.time::{ Duration }\n\
                   trait Named {\n    [char] .name()\n}\n@copy\nstruct P(u32 n)\nimpl P { u32 .get() { this.n } }\n\
                   impl Named for P { [char] .name() { \"p\" } }\n@copy @impl(Fmt)\nenum E(A, B)\n\
                   impl E { u1 .is_a() { this == E::A } }\n\
                   u8 main() {\n    x := 5u32\n    f := 1.5f32\n    ch := 'c'\n    [u32; 2] arr = [1, 2]\n    \
                   []char sl = \"ab\"\n    []u32 nums = &arr\n    [char] text = \"ab\"\n    [u32] grow = arr\n    \
                   Path p = \"a\"\n    d := Duration::from_millis(5)\n    pp := P(1)\n    e := E::A\n";
    let cases: [(&str, &[&str]); 22] = [
        ("    \"yo\".", &["to_str", "trim", "len", "starts_with", "clone"]),
        ("    q := \"yo\".", &["to_str", "split"]),
        // an argument of a call that is not closed yet: the parser skipped the statement
        ("    io::println(\"yo\".", &["to_str", "to_upper", "len"]),
        ("    q := 'c'.", &["to_str", "is_digit", "cmp"]),
        ("    q := 5.", &["to_str", "try_add", "max"]),
        ("    q := 5u32.", &["to_str", "is_power_of_two"]),
        ("    q := 1.5.", &["to_str", "sqrt", "floor"]),
        ("    q := x.", &["to_str", "count_ones", "clamp", "eq"]),
        ("    q := f.", &["to_str", "abs", "is_nan"]),
        ("    q := ch.", &["to_str", "is_space"]),
        ("    q := arr.", &["len", "to_str", "sort", "contains", "to_array"]),
        ("    q := sl.", &["len", "to_str", "trim", "position", "index_of", "copy"]),
        ("    q := nums.", &["len", "to_str", "binary_search"]),
        ("    q := text.", &["len", "push", "pop", "to_str", "clone", "trim", "append"]),
        ("    q := grow.", &["len", "push", "swap_remove", "to_str", "sort", "clear"]),
        ("    q := p.", &["parent", "read_dir", "trim", "to_str"]),
        ("    q := d.", &["as_millis", "to_str", "eq"]),
        ("    q := pp.", &["n", "get", "name", "clone"]),
        ("    q := e.", &["is_a", "to_str", "eq", "clone"]),
        ("    q := u32::", &["parse", "MAX", "MIN", "BITS", "parse_radix"]),
        ("    q := f32::", &["MAX", "EPSILON", "NAN", "parse"]),
        ("    q := f64::", &["parse", "INFINITY"]),
    ];
    for (version, (line, expected)) in cases.into_iter().enumerate() {
        let text = format!("{program}{line}\n    0\n}}\n");
        match version {
            0 => client.open(&main, &text),
            _ => client.change(&main, version as i32 + 1, &text),
        }
        let items = client.completions_after(&main, &text, line, 0);
        let labels: Vec<&str> = items.iter().map(|i| i.split(": ").next().unwrap()).collect();
        for name in expected {
            assert!(labels.contains(name), "`{line}` offers no `{name}`: {labels:?}");
        }
        let mut unique = labels.clone();
        unique.sort();
        unique.dedup();
        assert_eq!(unique.len(), labels.len(), "`{line}` offers a name twice: {labels:?}");
    }
    // a text literal has no methods of the types it converts to (a call is looked up on the receiver's own type)
    let text = format!("{program}    q := \"yo\".\n    0\n}}\n");
    client.change(&main, 30, &text);
    let items = client.completions_after(&main, &text, "\"yo\".", 0);
    assert!(!items.iter().any(|i| i.starts_with("parent:") || i.starts_with("try_add:")), "{items:?}");
    client.shutdown();
}

/// D116: in a pattern, the variants of the matched enum are offered (they are written without their enum).
#[test]
fn completion_offers_the_variants_of_the_matched_enum_in_patterns() {
    let main = uri(&workspace("completion_patterns").join("main.oof"));
    let text = "@copy enum Opt(Some(u32 v), Nothing)\nu32 f(&Opt o) {\n    match o {\n        Some(v) => v,\n        N => 0\n    }\n}\n\
                u8 main() { 0 }\n";
    let mut client = Client::start();
    client.open(&main, text);
    let items = client.completions_after(&main, text, "        N", 0);
    assert!(items.iter().any(|i| i.starts_with("Nothing: ")), "{items:#?}");
    assert!(items.iter().any(|i| i.starts_with("Some: ")), "{items:#?}");
    // not in the body of an arm
    let items = client.completions_after(&main, text, "=> v", 0);
    assert!(!items.iter().any(|i| i.starts_with("Nothing: ")), "{items:#?}");
    client.shutdown();
}

/// Constants in patterns are the constants of expressions: completion offers those of the matched type first, hover, go
/// to definition, rename and the semantic tokens treat both alike.
#[test]
fn constants_in_patterns_are_uses_of_the_constants() {
    let dir = workspace("constant_patterns");
    let codes_text = "/// Nothing has this name.\npub i64 NOT_FOUND = 2\npub i64 DENIED = 3\n";
    std::fs::write(dir.join("codes.oof"), codes_text).unwrap();
    let (main, codes) = (uri(&dir.join("main.oof")), uri(&dir.join("codes.oof")));
    let text = "use .codes\ni64 LIMIT = 9\n[]char NAME = \"x\"\nu32 f(i64 code) {\n    match code {\n        \
                codes::NOT_FOUND => 1,\n        LIMIT..=i64::MAX => 2,\n        _ => 0,\n    }\n}\n\
                u8 main() { if NAME.len == 1 { f(LIMIT) as u8 } else { 1 } }\n";
    let mut client = Client::start();
    client.open(&main, text);
    assert_eq!(client.diagnostics(&main), Vec::<Value>::new());
    let hover = client.hover(&main, text, "NOT_FOUND", 0).unwrap();
    assert!(hover.contains("i64 NOT_FOUND") && hover.contains("Nothing has this name."), "{hover}");
    let hover = client.hover(&main, text, "MAX", 0).unwrap();
    assert!(hover.contains("i64 MAX = 9223372036854775807") && hover.contains("*associated constant* of `i64`"), "{hover}");
    let (path, contents, start) = client.definition_in_file(&main, text, "NOT_FOUND", 0);
    assert!(path.ends_with("codes.oof"), "{}", path.display());
    assert_eq!(start, position(&contents, "NOT_FOUND", 0));

    let mut params = at(&main, text, "LIMIT", 1);
    params["newName"] = json!("HIGHEST");
    let found = edits(&client.request("textDocument/rename", params));
    let expected: Vec<_> = (0..3).map(|n| (main.clone(), position(text, "LIMIT", n), "HIGHEST".to_string())).collect();
    assert_eq!(found, expected);
    let mut params = at(&main, text, "NOT_FOUND", 0);
    params["newName"] = json!("MISSING");
    let found = edits(&client.request("textDocument/rename", params));
    let expected = [(main.clone(), position(text, "NOT_FOUND", 0)), (codes, position(codes_text, "NOT_FOUND", 0))];
    let mut places: Vec<_> = found.into_iter().map(|(uri, start, _)| (uri, start)).collect();
    places.sort_by_key(|(uri, _)| *uri != main);
    assert_eq!(places, expected);

    let tokens = semantic_tokens(&mut client, &main, text);
    let limits: Vec<_> = tokens.iter().filter(|(t, ..)| t == "LIMIT").collect();
    assert_eq!(limits.len(), 3, "{tokens:?}");
    // the token of the pattern is that of the expression `f(LIMIT)`
    assert_eq!(limits[1], limits[2]);

    let items = client.completions_after(&main, text, "        LI", 0);
    let rank = |name: &str| items.iter().position(|i| i.starts_with(name)).unwrap_or_else(|| panic!("{name}: {items:#?}"));
    assert!(rank("LIMIT: ") < rank("NAME: "), "{items:#?}");
    let items = client.completions_after(&main, text, "codes::", 0);
    assert!(items.iter().any(|i| i.starts_with("DENIED: ")), "{items:#?}");
    client.shutdown();
}

/// D228: in a pattern on a stored result, `Ok` and `Err` are offered; on a caught error of an enum set, the variants
/// of its enums.
#[test]
fn completion_offers_the_variants_of_results_and_error_sets_in_patterns() {
    let main = uri(&workspace("completion_results").join("main.oof"));
    let text = "@copy enum ParseErr(Empty, Bad)\n@copy enum IoErr(Gone)\nu32 f() !ParseErr | IoErr { 0 }\n\
                u32 g() {\n    r := f()\n    match r {\n        Ok(v) => v,\n        E => 0\n    }\n}\n\
                u32 h() {\n    f() catch e {\n        match e {\n            G => 0,\n            _ => 1\n        }\n    }\n}\n\
                u8 main() { 0 }\n";
    let mut client = Client::start();
    client.open(&main, text);
    let items = client.completions_after(&main, text, "        E", 0);
    assert!(items.iter().any(|i| i.starts_with("Err: ")) && items.iter().any(|i| i.starts_with("Ok: ")), "{items:#?}");
    let items = client.completions_after(&main, text, "            G", 0);
    assert!(items.iter().any(|i| i.starts_with("Gone: ")) && items.iter().any(|i| i.starts_with("Empty: ")), "{items:#?}");
    client.shutdown();
}

/// D120: where a value of an enum is expected, its variants are offered (they are written without their enum).
#[test]
fn completion_offers_the_variants_of_the_expected_enum() {
    let main = uri(&workspace("completion_expected").join("main.oof"));
    let text = "@copy enum Res(OK(u32 v), FAILED)\nu0 take(Res r) {}\nu8 main() {\n    Res r = FA\n    take(O)\n    0\n}\n";
    let mut client = Client::start();
    client.open(&main, text);
    let items = client.completions_after(&main, text, "= FA", 0);
    assert!(items.iter().any(|i| i.starts_with("FAILED: ")), "{items:#?}");
    let items = client.completions_after(&main, text, "take(O", 0);
    assert!(items.iter().any(|i| i.starts_with("OK: ")), "{items:#?}");
    client.shutdown();
}

/// After `oof::`, the variants of the enclosing function's error type are offered (qualified where a name occurs in
/// several of its enums), documented with the declaration of their enum.
#[test]
fn completion_offers_the_errors_a_function_may_raise() {
    let main = uri(&workspace("completion_errors").join("main.oof"));
    let text = "/// Parsing failed.\n@copy enum ParseErr( EMPTY, BAD )\n@copy enum IoErr( BAD, GONE )\n@copy enum Other( X )\n\
                u32 parse([]char s) !ParseErr | IoErr {\n    if s.len == 0 { oof::EMPTY }\n    0\n}\nu8 main() { 0 }\n";
    let mut client = Client::start();
    client.open(&main, text);
    let params = |needle: &str| {
        let offset = text.find(needle).unwrap() + needle.len();
        let line = text[..offset].matches('\n').count();
        let character = text[..offset].rsplit('\n').next().unwrap().len();
        json!({ "textDocument": { "uri": main }, "position": { "line": line, "character": character } })
    };
    let result = client.request("textDocument/completion", params("oof::"));
    let items = result.as_array().unwrap();
    let mut labels: Vec<&str> = items.iter().map(|i| i["label"].as_str().unwrap()).collect();
    labels.sort();
    assert_eq!(labels, ["EMPTY", "GONE", "IoErr::BAD", "ParseErr::BAD"]);
    let empty = items.iter().find(|i| i["label"] == "EMPTY").unwrap();
    let docs = empty["documentation"]["value"].as_str().unwrap();
    assert!(docs.contains("enum ParseErr") && docs.contains("Parsing failed."), "{docs}");
    // D144: in a function without an error type, the variants of every visible plain enum (for `oof::V!!`)
    let text = "@copy enum ParseErr( EMPTY, BAD )\n@copy enum Other( X )\nu8 main() {\n    oof::\n}\n";
    client.change(&main, 2, text);
    let offset = json!({ "line": 3, "character": 9 });
    let result = client.request("textDocument/completion", json!({ "textDocument": { "uri": main }, "position": offset }));
    let mut labels: Vec<&str> = result.as_array().unwrap().iter().map(|i| i["label"].as_str().unwrap()).collect();
    labels.sort();
    assert!(labels.starts_with(&["BAD", "EMPTY"]) && labels.contains(&"X"), "{labels:?}");
    client.shutdown();
}

/// The dependencies that poof recorded for a project (`target/dependencies`): their modules are completed after
/// `dep.`, and go to definition and hover lead into their files.
#[test]
fn dependencies_recorded_by_poof_are_navigable() {
    let dir = workspace("dependencies");
    let (app, lib) = (dir.join("app"), dir.join("greet"));
    std::fs::create_dir_all(app.join("target")).unwrap();
    std::fs::create_dir_all(lib.join("src")).unwrap();
    std::fs::write(app.join("poof.toml"), "[package]\nname = \"app\"\n").unwrap();
    std::fs::write(app.join("target/dependencies"), format!("greet={}\n", lib.display())).unwrap();
    let lib_text = "use .words\n\n/// Greets.\npub u8 hello() { words::LEN }\n";
    std::fs::write(lib.join("src/lib.oof"), lib_text).unwrap();
    std::fs::write(lib.join("src/words.oof"), "pub u8 LEN = 5\n").unwrap();
    let main = uri(&app.join("main.oof"));
    let text = "use dep.greet\n\nu8 main() { greet::hello() }\n";
    let mut client = Client::start();
    client.open(&main, text);
    assert_eq!(client.diagnostics(&main), Vec::<Value>::new());
    let (file, contents, start) = client.definition_in_file(&main, text, "hello", 0);
    assert_eq!(file, lib.join("src/lib.oof"));
    assert_eq!(start, position(&contents, "hello", 0));
    let hover = client.request("textDocument/hover", at(&main, text, "hello", 0));
    assert!(hover.to_string().contains("Greets."), "{hover}");
    let completions = |client: &mut Client, text: &str, needle: &str| -> Vec<String> {
        client.change(&main, 2, text);
        let items = client.completions_after(&main, text, needle, 0);
        let mut labels: Vec<String> = items.iter().map(|i| i.split(": ").next().unwrap().to_string()).collect();
        labels.sort();
        labels
    };
    assert_eq!(completions(&mut client, "use dep.\nu8 main() { 0 }\n", "use dep."), ["greet"]);
    assert_eq!(completions(&mut client, "use dep.greet.\nu8 main() { 0 }\n", "use dep.greet."), ["::hello", "words"]);
    client.shutdown();
}

/// In `use` items: the roots, the library modules, the modules and directories next to the file (unsaved
/// ones included) or below the source root, and the public items of a module after `::`.
#[test]
fn completion_offers_modules_and_their_items_in_use_items() {
    let dir = workspace("completion_use");
    std::fs::create_dir_all(dir.join("geo")).unwrap();
    std::fs::write(dir.join("util.oof"), "pub u8 answer() { 42 }\nu8 hidden() { 0 }\n").unwrap();
    std::fs::write(dir.join("geo").join("shapes.oof"), "@copy pub struct Circle(f32 r)\n").unwrap();
    std::fs::write(dir.join("notes.md"), "").unwrap();
    let (main, draft) = (uri(&dir.join("main.oof")), uri(&dir.join("draft.oof")));
    let mut client = Client::start();
    client.open(&draft, "pub u8 f() { 0 }\n");
    let labels = |client: &mut Client, text: &str, needle: &str| -> Vec<String> {
        client.change(&main, 2, text);
        let items = client.completions_after(&main, text, needle, 0);
        let mut labels: Vec<String> = items.iter().map(|i| i.split(": ").next().unwrap().to_string()).collect();
        labels.sort();
        labels
    };
    client.open(&main, "u8 main() { 0 }\n");
    let text = "use .\nu8 main() { 0 }\n";
    assert_eq!(labels(&mut client, text, "use ."), ["draft", "geo", "util"], "the unsaved `draft`, not `main` itself");
    let text = "use src.geo.\nu8 main() { 0 }\n";
    assert_eq!(labels(&mut client, text, "use src.geo."), ["shapes"]);
    let text = "use std.\nu8 main() { 0 }\n";
    let std = [
        "array", "atomic", "bits", "cmp", "collections", "fmt", "fs", "hash", "io", "math", "mem", "meta", "net", "num",
        "prelude", "process", "random", "range", "regex", "str", "test", "thread", "time",
    ];
    assert_eq!(labels(&mut client, text, "use std."), std);
    let text = "use \nu8 main() { 0 }\n";
    assert_eq!(labels(&mut client, text, "use "), ["cix", "dep", "rt", "sal", "src", "std"]);
    // items: of a module that the program does not load yet, and of a loaded one
    let text = "use .util::\nu8 main() { 0 }\n";
    assert_eq!(labels(&mut client, text, "use .util::"), ["answer"]);
    let text = "use .geo.shapes\nuse .geo.shapes::{ \nu8 main() { 0 }\n";
    assert_eq!(labels(&mut client, text, "shapes::{ "), ["Circle"]);
    // the items of a module after a `.`, as `::name`; the submodules after `::`, as `.name`
    let text = "use .util.\nu8 main() { 0 }\n";
    assert_eq!(labels(&mut client, text, "use .util."), ["::answer"]);
    let text = "use std.io.\nu8 main() { 0 }\n";
    assert!(labels(&mut client, text, "use std.io.").contains(&"::println".to_string()));
    let text = "use std::\nu8 main() { 0 }\n";
    let names: Vec<String> = std.iter().map(|m| format!(".{m}")).collect();
    assert_eq!(labels(&mut client, text, "use std::"), names);
    // accepting one writes the name and corrects the separator
    let edit = |client: &mut Client, text: &str, needle: &str, label: &str| -> (Value, Value) {
        client.change(&main, 2, text);
        let offset = text.find(needle).unwrap() + needle.len();
        let position = json!({ "line": 0, "character": offset });
        let result = client.request("textDocument/completion", json!({ "textDocument": { "uri": main }, "position": position }));
        let item = result.as_array().unwrap().iter().find(|i| i["label"] == label).cloned().expect(label);
        (item["insertText"].clone(), item["additionalTextEdits"][0].clone())
    };
    let (insert, fix) = edit(&mut client, "use .util.\nu8 main() { 0 }\n", "use .util.", "::answer");
    assert_eq!(insert, json!("answer"));
    assert_eq!(fix, json!({ "range": { "start": { "line": 0, "character": 9 }, "end": { "line": 0, "character": 10 } }, "newText": "::" }));
    let (insert, fix) = edit(&mut client, "use std::\nu8 main() { 0 }\n", "use std::", ".io");
    assert_eq!(insert, json!("io"));
    assert_eq!(fix, json!({ "range": { "start": { "line": 0, "character": 7 }, "end": { "line": 0, "character": 9 } }, "newText": "." }));
    client.shutdown();
}

/// The names a module re-exports (`pub use sal.fs::{ File, FileKind as Kind }` in `std.fs`) are offered under the
/// name they are bound to, in `use` items (module loaded or not) and after `fs::` in expressions, with the functions
/// `std.fs` adds to `File` after `File::`; hover and go to definition lead to the original declaration.
#[test]
fn completion_offers_re_exported_items() {
    let main = uri(&workspace("completion_re_exports").join("main.oof"));
    let mut client = Client::start();
    let labels = |client: &mut Client, text: &str, needle: &str| -> Vec<String> {
        client.change(&main, 2, text);
        let items = client.completions_after(&main, text, needle, 0);
        items.iter().map(|i| i.split(": ").next().unwrap().to_string()).collect()
    };
    client.open(&main, "u8 main() { 0 }\n");
    let expected = ["File", "FsErr", "Metadata", "Kind"];
    // `std.fs` is not loaded: its source is read
    let text = "use std.fs::\nu8 main() { 0 }\n";
    let items = labels(&mut client, text, "use std.fs::");
    assert!(expected.iter().all(|e| items.iter().any(|i| i == e)), "{items:?}");
    assert!(!items.iter().any(|i| i == "FileKind" || i == "OpenFlags"), "{items:?}");
    // after `use std.fs.` the same items are offered as `::File` (accepting one corrects the separator)
    let text = "use std.fs.\nu8 main() { 0 }\n";
    let items = labels(&mut client, text, "use std.fs.");
    assert!(expected.iter().all(|e| items.iter().any(|i| *i == format!("::{e}"))), "{items:?}");
    // `std.fs` is loaded
    let text = "use std.fs\nuse std.fs::{ \nu8 main() { 0 }\n";
    let items = labels(&mut client, text, "std.fs::{ ");
    assert!(expected.iter().all(|e| items.iter().any(|i| i == e)), "{items:?}");
    assert!(!items.iter().any(|i| i == "FileKind"), "{items:?}");
    // in an expression
    let text = "use std.fs\nu8 main() {\n    k := fs::\n    0\n}\n";
    let items = labels(&mut client, text, "fs::");
    assert!(expected.iter().all(|e| items.iter().any(|i| i == e)), "{items:?}");
    // the associated functions that `std.fs` declares for `File` of `sal.fs`, next to those of `sal.fs`
    for (text, needle) in [
        ("use std.fs::{ File }\nu8 main() {\n    f := File::\n    0\n}\n", "File::"),
        ("use std.fs\nu8 main() {\n    f := fs::File::\n    0\n}\n", "fs::File::"),
    ] {
        let items = labels(&mut client, text, needle);
        let opening = ["open", "create", "append", "from_fd"];
        assert!(opening.iter().all(|e| items.iter().any(|i| i == e)), "{items:?}");
    }
    // hover and go to definition of a re-exported name lead to `sal.fs`
    let text = "use std.fs::{ Kind }\nu8 main() {\n    Kind k = Kind::Dir\n    0\n}\n";
    client.change(&main, 3, text);
    let hover = client.hover(&main, text, "Kind", 1).unwrap();
    assert!(hover.contains("FileKind"), "{hover}");
    let (path, contents, start) = client.definition_in_file(&main, text, "Kind", 1);
    assert!(path.ends_with("sal/ports/posix/fs.oof"), "{}", path.display());
    let mut declaration = position(&contents, "enum FileKind", 0);
    declaration["character"] = json!(declaration["character"].as_u64().unwrap() + "enum ".len() as u64);
    assert_eq!(start, declaration);
    client.shutdown();
}

/// Attributes are completed from the compiler's attribute table: after `@` the ones that apply to the next item (with
/// a snippet for the arguments of `@impl`), before a function type its capabilities, after `@!` at the start of a
/// module the inner ones, and the arguments inside `@impl(`; removed attributes such as `@affine` are never offered.
#[test]
fn completion_offers_the_attributes_valid_at_the_position() {
    let main = uri(&workspace("completion_attributes").join("main.oof"));
    let mut client = Client::start();
    client.open(&main, "u8 main() { 0 }\n");
    let mut version = 1;
    let mut labels = |client: &mut Client, text: &str, needle: &str| -> Vec<String> {
        version += 1;
        client.change(&main, version, text);
        let items = client.completions_after(&main, text, needle, 0);
        let mut labels: Vec<String> = items.iter().map(|i| i.split(':').next().unwrap().to_string()).collect();
        labels.sort();
        labels
    };
    let text = "@\nstruct P(i32 x)\nu8 main() { 0 }\n";
    assert_eq!(labels(&mut client, text, "@"), ["affine", "allow", "copy", "impl", "linear"]);
    // a type is either `@copy`, `@affine` or `@linear`
    let text = "@copy\n@\nstruct P(i32 x)\nu8 main() { 0 }\n";
    assert_eq!(labels(&mut client, text, "@copy\n@"), ["allow", "impl"]);
    let text = "@\nmut i32 counter = 0\nu8 main() { 0 }\n";
    assert_eq!(labels(&mut client, text, "@"), ["allow", "const", "tls"]);
    let text = "@copy struct P(i32 x)\nimpl P {\n    @\n    u0 drop(Self self) {}\n}\nu8 main() { 0 }\n";
    let destructor = [
        "allow", "diverges", "halts", "halts(input)", "implicit", "implicit(on_error)", "implicit_discardable", "noalloc", "nopanic",
        "nowait", "pure", "static", "static(all)", "static(arith)", "static(bounds)", "static(contract)", "static(memory)", "static(stack)", "strict",
        "strict(all)", "strict(arith)", "strict(bounds)", "strict(contract)", "strict(memory)", "strict(stack)",
    ];
    assert_eq!(labels(&mut client, text, "    @"), destructor);
    // a constructor's result is never discarded
    let text = "@copy struct P(i32 x)\nimpl P {\n    @\n    Self init(u8 a) { Self(1) }\n}\nu8 main() { 0 }\n";
    let constructor = [
        "allow", "diverges", "halts", "halts(input)", "implicit", "implicit(on_error)", "noalloc", "nopanic", "nowait", "pure",
        "static", "static(all)", "static(arith)", "static(bounds)", "static(contract)", "static(memory)", "static(stack)", "strict",
        "strict(all)", "strict(arith)", "strict(bounds)", "strict(contract)", "strict(memory)", "strict(stack)",
    ];
    assert_eq!(labels(&mut client, text, "    @"), constructor);
    // capabilities (D170): on functions, and as qualifiers of function types (only those, and each once)
    let text = "@nowait\n@\nu0 handler() {}\nu8 main() { 0 }\n";
    let on_fn = labels(&mut client, text, "@nowait\n@");
    assert!(on_fn.contains(&"noalloc".to_string()) && !on_fn.contains(&"nowait".to_string()), "{on_fn:?}");
    let text = "u0 run(@ fn u0 (u8) f) {}\nu8 main() { 0 }\n";
    assert_eq!(labels(&mut client, text, "run(@"), ["halts", "noalloc", "nopanic", "nowait", "pure"]);
    let text = "u0 run(@nowait @ fn u0 (u8) f) {}\nu8 main() { 0 }\n";
    assert_eq!(labels(&mut client, text, "@nowait @"), ["halts", "noalloc", "nopanic", "pure"]);
    // `@test` only on functions of a module
    let text = "@\nu0 check() {}\nu8 main() { 0 }\n";
    assert!(labels(&mut client, text, "@").contains(&"test".to_string()));
    // `@noescape` only in `extern` blocks
    let text = "extern \"C\" {\n    @\n    i32 puts(#char s)\n}\nu8 main() { 0 }\n";
    assert!(labels(&mut client, text, "    @").contains(&"noescape".to_string()));
    let text = "@!\nu8 main() { 0 }\n";
    let module = [
        "allow", "static", "static(all)", "static(arith)", "static(bounds)", "static(contract)", "static(memory)", "static(stack)", "strict", "strict(all)",
        "strict(arith)", "strict(bounds)", "strict(contract)", "strict(memory)", "strict(stack)",
    ];
    assert_eq!(labels(&mut client, text, "@!"), module);
    let text = "u8 main() { 0 }\n@!\n";
    assert!(labels(&mut client, text, "@!").is_empty(), "inner attributes only at the start of a module");
    // the categories of a mode that are not written yet
    let text = "@strict(\nu8 main() { 0 }\n";
    assert_eq!(labels(&mut client, text, "@strict("), ["all", "arith", "bounds", "contract", "memory", "stack"]);
    let text = "@strict(bounds, )\nu8 main() { 0 }\n";
    assert_eq!(labels(&mut client, text, "@strict(bounds, "), ["all", "arith", "contract", "memory", "stack"]);
    let text = "@impl(\nstruct P(i32 x)\nu8 main() { 0 }\n";
    assert_eq!(labels(&mut client, text, "@impl("), ["Clone", "Eq", "Fmt", "Hash", "Ord"]);
    // the traits already listed are not offered again, nor `Clone` for a type with link fields (D138)
    let text = "@impl(Clone, )\nstruct P(i32 x)\nu8 main() { 0 }\n";
    assert_eq!(labels(&mut client, text, "@impl(Clone, "), ["Eq", "Fmt", "Hash", "Ord"]);
    let text = "@impl()\nstruct P(&i32 r)\nu8 main() { 0 }\n";
    assert_eq!(labels(&mut client, text, "@impl("), ["Eq", "Fmt", "Hash", "Ord"]);
    // the arguments of `@impl` are a snippet, every item says what the attribute does
    let text = "@\nstruct P(i32 x)\nu8 main() { 0 }\n";
    assert_eq!(labels(&mut client, text, "@"), ["affine", "allow", "copy", "impl", "linear"]);
    let offset = json!({ "line": 0, "character": 1 });
    let result = client.request("textDocument/completion", json!({ "textDocument": { "uri": main }, "position": offset }));
    let item = result.as_array().unwrap().iter().find(|i| i["label"] == "impl").expect("`impl`");
    assert_eq!((item["insertText"].as_str(), item["insertTextFormat"].as_u64()), (Some("impl($1)"), Some(2)), "{item}");
    assert!(item["documentation"].as_str().unwrap().contains("lets the compiler implement"), "{item}");
    // `(` and `,` trigger completion only in the arguments of an attribute
    let text = "u8 f(u8 a, u8 b) { a }\nu8 main() { f(1, 2) }\n";
    client.change(&main, 99, text);
    let position = json!({ "line": 1, "character": 14 });
    let context = json!({ "triggerKind": 2, "triggerCharacter": "(" });
    let params = json!({ "textDocument": { "uri": main }, "position": position, "context": context });
    let result = client.request("textDocument/completion", params);
    assert!(result.as_array().is_some_and(|a| a.is_empty()), "{result}");
    client.shutdown();
}

const MOVE_PROGRAM: &str = "use std.thread\n@linear struct Tok(u32 n)\nimpl Tok {\n    u32 redeem(Self self, u32 bonus) { n := self.n\n self->drop()\n n + bonus }\n    \
    u32 .peek() { this.n }\n    u0 drop(Self self) {}\n}\n@copy struct P(u32 x)\nimpl P {\n    u32 twice(Self self) { self.x * 2 }\n}\n\
    u8 main() {\n    t := Tok(1)\n    l := &t\n    c := P(1)\n    w := thread::spawn { 1 }\n";

/// D101: after the `.` of a receiver that may be passed by value, the functions taking it by value are offered as
/// `->name` (with their signature as detail and how the receiver is passed as label description), and accepting one
/// replaces the `.` by `->`; after `->`, only those functions are offered.
#[test]
fn completion_offers_consuming_functions_of_movable_receivers() {
    let main = uri(&workspace("completion_moves").join("main.oof"));
    let mut client = Client::start();
    let text = format!("{MOVE_PROGRAM}    q := t.\n}}\n");
    client.open(&main, &text);
    let items = client.completions_after(&main, &text, "t.", 0);
    let expected = ["n: u32 n", "peek: u32 .peek()", "->redeem: u32 redeem(Tok self, u32 bonus)", "->drop: u0 drop(Tok self)"];
    assert_eq!(items, expected);
    let redeem = client.completion_item(&main, &text, "t.", "->redeem");
    assert_eq!((redeem["filterText"].clone(), redeem["insertText"].clone()), (json!("redeem"), json!("redeem")));
    assert_eq!(redeem["labelDetails"]["description"], json!("moves `t`"));
    let edit = &redeem["additionalTextEdits"][0];
    assert_eq!((edit["newText"].clone(), edit["range"]["start"]["character"].clone()), (json!("->"), json!(10)));
    // links are not moved
    let text = format!("{MOVE_PROGRAM}    q := l.\n}}\n");
    client.change(&main, 2, &text);
    let items = client.completions_after(&main, &text, "l.", 0);
    assert!(!items.iter().any(|i| i.starts_with("->")), "{items:#?}");
    // a copy value is passed as a copy
    let text = format!("{MOVE_PROGRAM}    q := c.\n}}\n");
    client.change(&main, 3, &text);
    assert_eq!(client.completions_after(&main, &text, "c.", 0), ["x: u32 x", "clone: Self .clone()", "->twice: u32 twice(P self)"]);
    let twice = client.completion_item(&main, &text, "c.", "->twice");
    assert_eq!(twice["labelDetails"]["description"], json!("copies `c`"));
    let text = format!("{MOVE_PROGRAM}    q := w.\n}}\n");
    client.change(&main, 4, &text);
    let expected = ["->join: T join(Future[T] f)", "->cancel: u0 cancel(Future[T] f)"];
    assert_eq!(client.completions_after(&main, &text, "w.", 0), expected);
    let join = client.completion_item(&main, &text, "w.", "->join");
    assert_eq!(join["labelDetails"]["description"], json!("moves `w`"));
    let text = format!("{MOVE_PROGRAM}    q := c->\n}}\n");
    client.change(&main, 5, &text);
    assert_eq!(client.completions_after(&main, &text, "c->", 0), vec!["twice: u32 twice(P self)"]);
    client.shutdown();
}

const AFFINE_PROGRAM: &str = "@affine struct Pt(u32 x)\nimpl Pt {\n    pub u0 consume(Self self) {}\n    \
    pub Self with_x(Self self, u32 x) { Pt(x) }\n    pub u32 .get() { this.x }\n}\n\
    @affine struct Box[T](T v)\nimpl Box[T] { u0 consume(Self self) {} }\nimpl Box[u32] { u32 open(Self self) { self.v } }\n\
    struct Line(Pt from, Pt to)\nu8 main() {\n    p := Pt(1)\n    a := Box(1u32)\n    b := Box(1i64)\n    \
    l := Line(Pt(1), Pt(2))\n";

/// D101 for affine structs, fields, temporaries and generic instances: the functions taking
/// `Self` by value are offered after `.` as `->name`.
#[test]
fn completion_offers_consuming_functions_of_affine_values() {
    let main = uri(&workspace("completion_affine_moves").join("main.oof"));
    let mut client = Client::start();
    let text = format!("{AFFINE_PROGRAM}    p.\n    return 0\n}}\n");
    client.open(&main, &text);
    let items = client.completions_after(&main, &text, "    p.", 0);
    let expected = ["x: u32 x", "get: u32 .get()", "->consume: u0 consume(Pt self)", "->with_x: Pt with_x(Pt self, u32 x)"];
    assert_eq!(items, expected);
    let with_x = client.completion_item(&main, &text, "    p.", "->with_x");
    assert_eq!(with_x["labelDetails"]["description"], json!("moves `p`"));
    let dot = position(&text, "    p.", 0);
    let edit = &with_x["additionalTextEdits"][0];
    assert_eq!(edit["newText"], json!("->"));
    assert_eq!(edit["range"]["start"], json!({ "line": dot["line"], "character": 5 }));
    assert_eq!(edit["range"]["end"], json!({ "line": dot["line"], "character": 6 }));
    // a field of a local and a temporary
    let cases = [("l.from.", "moves `l.from`", 2), ("Pt(3).", "moves the value", 3)];
    for (receiver, passed, version) in cases {
        let text = format!("{AFFINE_PROGRAM}    q := {receiver}\n    return 0\n}}\n");
        client.change(&main, version, &text);
        let consume = client.completion_item(&main, &text, receiver, "->consume");
        assert_eq!(consume["labelDetails"]["description"], json!(passed), "{receiver}");
    }
    // the functions of an impl of another instance do not apply (D131)
    let text = format!("{AFFINE_PROGRAM}    a.\n    return 0\n}}\n");
    client.change(&main, 4, &text);
    let items = client.completions_after(&main, &text, "    a.", 0);
    assert_eq!(items, ["v: T v", "->consume: u0 consume(Box[T] self)", "->open: u32 open(Box[u32] self)"]);
    let text = format!("{AFFINE_PROGRAM}    b.\n    return 0\n}}\n");
    client.change(&main, 5, &text);
    let items = client.completions_after(&main, &text, "    b.", 0);
    assert_eq!(items, ["v: T v", "->consume: u0 consume(Box[T] self)"]);
    client.shutdown();
}

impl Client {
    /// The completion item labelled `label` at the end of the first occurrence of `needle` in the document `uri`
    /// with contents `text`.
    fn completion_item(&mut self, uri: &str, text: &str, needle: &str, label: &str) -> Value {
        let offset = text.find(needle).unwrap() + needle.len();
        let line = text[..offset].matches('\n').count();
        let character = text[..offset].rsplit('\n').next().unwrap().encode_utf16().count();
        let params = json!({ "textDocument": { "uri": uri }, "position": { "line": line, "character": character } });
        let result = self.request("textDocument/completion", params);
        let items = result.as_array().unwrap();
        items.iter().find(|i| i["label"] == label).unwrap_or_else(|| panic!("no `{label}` in {result}")).clone()
    }
}

const POSTFIX_PROGRAM: &str = "use sal.heap\npub struct Vector[T](#own T buf, usize cap, usize len)\nimpl Vector[T] {\n    \
    @implicit\n    pub u0 drop(Self self) {\n        buf, .. := self\n        buf->\n    }\n}\nu8 main() { 0 }\n";

/// The text `text` after applying the edits of the completion item `item` (ASCII text, edits that do not overlap).
fn apply_item(text: &str, item: &Value) -> String {
    let mut edits: Vec<&Value> = item["additionalTextEdits"].as_array().map(|a| a.iter().collect()).unwrap_or_default();
    edits.push(&item["textEdit"]);
    let offset = |p: &Value| {
        let line = p["line"].as_u64().unwrap() as usize;
        let start: usize = text.split_inclusive('\n').take(line).map(str::len).sum();
        start + p["character"].as_u64().unwrap() as usize
    };
    let mut spans: Vec<(usize, usize, &str)> = edits
        .iter()
        .map(|e| (offset(&e["range"]["start"]), offset(&e["range"]["end"]), e["newText"].as_str().unwrap()))
        .collect();
    spans.sort_by_key(|s| std::cmp::Reverse(s.0));
    let mut out = text.to_string();
    for (lo, hi, new) in spans {
        out.replace_range(lo..hi, new);
    }
    out
}

/// Postfix completion: after `p->` for an owning raw pointer, `ignore` and the visible freeing functions (with
/// `unsafe` and the conversion they need) are offered; accepting one rewrites the receiver into the call.
#[test]
fn completion_offers_postfix_calls_that_consume_an_owning_raw_pointer() {
    let main = uri(&workspace("completion_postfix_raw").join("main.oof"));
    let mut client = Client::start();
    client.open(&main, POSTFIX_PROGRAM);
    let items = client.completions_after(&main, POSTFIX_PROGRAM, "buf->", 0);
    let labels: Vec<&str> = items.iter().map(|i| i.split(": ").next().unwrap()).collect();
    assert_eq!(labels, ["ignore", "heap::dealloc"], "{items:#?}");
    let line = "        buf->\n";
    let free = client.completion_item(&main, POSTFIX_PROGRAM, "buf->", "heap::dealloc");
    assert_eq!((free["filterText"].clone(), free["sortText"].clone()), (json!("dealloc"), json!("2heap::dealloc")));
    let freed = apply_item(POSTFIX_PROGRAM, &free);
    assert_eq!(freed, POSTFIX_PROGRAM.replace(line, "        unsafe heap::dealloc(buf)\n"));
    let ignore = client.completion_item(&main, POSTFIX_PROGRAM, "buf->", "ignore");
    assert_eq!(ignore["labelDetails"]["description"], json!("ignore(buf)"));
    let ignored = apply_item(POSTFIX_PROGRAM, &ignore);
    assert_eq!(ignored, POSTFIX_PROGRAM.replace(line, "        ignore(buf)\n"));
    // the rewritten programs are valid
    client.shutdown();
    for text in [&freed, &ignored] {
        let errors: Vec<Value> = quiet_diagnostics(&main, text).into_iter().filter(|d| d["severity"] == json!(1)).collect();
        assert!(errors.is_empty(), "{text}: {errors:#?}");
    }
}

const POSTFIX_FNS_PROGRAM: &str = "struct Pt(u32 x)\nimpl Pt {\n    u32 .get() { this.x }\n    u0 drop(Self self) {}\n}\n\
    u0 show(&Pt p) {}\nu0 bump(&mut Pt p) {}\nu0 sink(Pt p) {}\nu32 twice(u32 n) { n * 2 }\n\
    u8 main() {\n    mut p := Pt(1)\n    l := &p\n";

/// Postfix completion of the functions in scope: after `x->` those taking `x` by value (after the functions of its
/// type), after `x.` those taking a link to it (after its members); a link is passed as it is.
#[test]
fn completion_offers_postfix_calls_of_the_functions_in_scope() {
    let main = uri(&workspace("completion_postfix_fns").join("main.oof"));
    let mut client = Client::start();
    let text = format!("{POSTFIX_FNS_PROGRAM}    p->\n    0\n}}\n");
    client.open(&main, &text);
    let items = client.completions_after(&main, &text, "p->", 0);
    assert_eq!(items, ["drop: u0 drop(Pt self)", "sink: u0 sink(Pt p)"]);
    let sink = client.completion_item(&main, &text, "p->", "sink");
    assert_eq!(apply_item(&text, &sink), format!("{POSTFIX_FNS_PROGRAM}    sink(p)\n    0\n}}\n"));
    let text = format!("{POSTFIX_FNS_PROGRAM}    p.\n    0\n}}\n");
    client.change(&main, 2, &text);
    let items = client.completions_after(&main, &text, "    p.", 0);
    let expected = ["x: u32 x", "get: u32 .get()", "->drop: u0 drop(Pt self)", "bump: u0 bump(&mut Pt p)", "show: u0 show(&Pt p)"];
    assert_eq!(items, expected);
    let bump = client.completion_item(&main, &text, "    p.", "bump");
    assert_eq!(apply_item(&text, &bump), format!("{POSTFIX_FNS_PROGRAM}    bump(&mut p)\n    0\n}}\n"));
    // a shared link is passed as it is, and only to the functions taking a shared link
    let text = format!("{POSTFIX_FNS_PROGRAM}    l.\n    0\n}}\n");
    client.change(&main, 3, &text);
    let show = client.completion_item(&main, &text, "    l.", "show");
    assert_eq!(show["labelDetails"]["description"], json!("show(l)"));
    let items = client.completions_after(&main, &text, "    l.", 0);
    assert!(!items.iter().any(|i| i.starts_with("bump")), "{items:#?}");
    // a value of a primitive type
    let text = format!("{POSTFIX_FNS_PROGRAM}    n := 3u32\n    n->\n    0\n}}\n");
    client.change(&main, 4, &text);
    assert_eq!(client.completions_after(&main, &text, "n->", 0), ["twice: u32 twice(u32 n)"]);
    client.shutdown();
}

/// After the `.` of a module (`heap.`), its items are offered as after `heap::`, labelled `::alloc`; accepting one
/// replaces the `.` by `::`.
#[test]
fn completion_after_the_dot_of_a_module_offers_its_items() {
    let main = uri(&workspace("completion_module_dot").join("main.oof"));
    let mut client = Client::start();
    let text = "use sal.heap\nu8 main() {\n    p := heap.\n    0\n}\n";
    client.open(&main, text);
    let items = client.completions_after(&main, text, "heap.", 0);
    let labels: Vec<&str> = items.iter().map(|i| i.split(": ").next().unwrap()).collect();
    for item in ["::alloc", "::dealloc", "::realloc", "::HeapErr"] {
        assert!(labels.contains(&item), "{item}: {items:#?}");
    }
    let alloc = client.completion_item(&main, text, "heap.", "::alloc");
    assert_eq!((alloc["filterText"].clone(), alloc["insertText"].clone()), (json!("alloc"), json!("alloc")));
    let edit = &alloc["additionalTextEdits"][0];
    let mut accepted = text.to_string();
    let dot = text.find("heap.").unwrap() + 4;
    assert_eq!(edit["range"]["start"]["character"], json!(dot - text.find("    p").unwrap()));
    accepted.replace_range(dot..dot + 1, edit["newText"].as_str().unwrap());
    accepted.insert_str(dot + 2, "alloc");
    assert!(accepted.contains("p := heap::alloc\n"), "{accepted}");
    // a local of the same name is no module
    let text = "use sal.heap\n@affine\nstruct S(u32 n)\nu8 main() {\n    heap := S(1)\n    k := heap.\n    0\n}\n";
    client.change(&main, 2, text);
    assert_eq!(client.completions_after(&main, text, "heap.", 0), ["n: u32 n"]);
    client.shutdown();
}

/// Inside a function an imported module is named by the name its `use` binds (`parser` for `use src.parser`), so
/// completion offers and inserts that name; a module path (`src.parser`, `std.fs`) is valid only in `use` items.
#[test]
fn completion_names_imported_modules_as_their_use_binds_them() {
    let dir = workspace("completion_module_names");
    std::fs::write(dir.join("parser.oof"), "/// Parses.\npub u32 parse() { 1 }\n").unwrap();
    let main = uri(&dir.join("main.oof"));
    let mut client = Client::start();
    let text = "use src.parser\nuse std.fs\nuse std.fs::{ File as Handle }\nu8 main() {\n    par\n    0\n}\n";
    client.open(&main, text);
    let items = client.completions_after(&main, text, "    par", 0);
    for expected in ["parser: module src.parser", "fs: module std.fs"] {
        assert!(items.contains(&expected.to_string()), "{expected}: {items:#?}");
    }
    assert!(items.iter().any(|i| i.starts_with("Handle: ")), "a renamed import: {items:#?}");
    let paths: Vec<&String> = items.iter().filter(|i| i.split(": ").next().unwrap().contains('.')).collect();
    assert!(paths.is_empty(), "no module paths outside `use` items: {paths:#?}");
    // accepting the item writes the bound name, which `::` continues with the module's items
    let item = client.completion_item(&main, text, "    par", "parser");
    let accepted = text.replace("    par\n", &format!("    {}\n", item["insertText"].as_str().unwrap_or("parser")));
    assert!(accepted.contains("    parser\n"), "{accepted}");
    let text = "use src.parser\nu8 main() {\n    n := parser::\n    0\n}\n";
    client.change(&main, 2, text);
    assert_eq!(client.completions_after(&main, text, "parser::", 0), ["parse: u32 parse()"]);
    // at the top level too: a type is named through the bound name
    let text = "use src.parser\npar\n";
    client.change(&main, 3, text);
    let items = client.completions_after(&main, text, "\npar", 0);
    assert!(items.contains(&"parser: module src.parser".to_string()), "{items:#?}");
    client.shutdown();
}

#[test]
fn move_calls_have_signature_help_and_method_tokens() {
    let main = uri(&workspace("move_calls").join("main.oof"));
    let mut client = Client::start();
    client.open(&main, MOVE_PROGRAM);
    let call = format!("{MOVE_PROGRAM}    x := t->redeem(");
    let help = client.signature_at_end(&main, 2, &call);
    assert_eq!(help, Some(("u32 redeem(Tok self, u32 bonus)".into(), "u32 bonus".into())));
    let text = format!("{MOVE_PROGRAM}    x := t->redeem(1) + w->join()\n    return 0\n}}\n");
    client.change(&main, 3, &text);
    let tokens = semantic_tokens(&mut client, &main, &text);
    let of =
        |name: &str| tokens.iter().filter(|(t, _, _)| t == name).map(|(_, ty, m)| (ty.clone(), m.clone())).next_back();
    assert_eq!(of("redeem"), Some(("method".into(), vec![])));
    assert_eq!(of("join"), Some(("method".into(), vec!["defaultLibrary".to_string()])));
    client.shutdown();
}

impl Client {
    /// The signature help at the end of `text` (the document `uri`): the label of the active signature, the active
    /// parameter as text, and the number of signatures.
    fn signature_at_end(&mut self, uri: &str, version: i32, text: &str) -> Option<(String, String)> {
        self.change(uri, version, text);
        let line = text.matches('\n').count();
        let character = text.rsplit('\n').next().unwrap().encode_utf16().count();
        let params = json!({ "textDocument": { "uri": uri }, "position": { "line": line, "character": character } });
        let help = self.request("textDocument/signatureHelp", params);
        let signature = help.get("signatures")?[help["activeSignature"].as_u64()? as usize].clone();
        let label = signature["label"].as_str().unwrap().to_string();
        let offsets = &signature["parameters"][help["activeParameter"].as_u64()? as usize]["label"];
        let (lo, hi) = (offsets[0].as_u64()? as usize, offsets[1].as_u64()? as usize);
        Some((label.clone(), label[lo..hi].to_string()))
    }
}

#[test]
fn signature_help_shows_the_parameter_of_the_argument_being_written() {
    let main = uri(&workspace("signature_help").join("main.oof"));
    let program = "@copy struct Point(i32 x, i32 y)\nimpl Point {\n    i32 .scaled(i32 k, i32 m) { this.x * k * m }\n}\n\
                   i32 add(i32 a, i32 b) { a + b }\nu8 main() {\n    p := Point(1, 2)\n";
    let mut client = Client::start();
    assert_eq!(client.capabilities["signatureHelpProvider"]["triggerCharacters"], json!(["(", ","]));
    client.open(&main, program);
    let add = ("i32 add(i32 a, i32 b)".to_string(), "i32 b".to_string());
    assert_eq!(client.signature_at_end(&main, 2, &format!("{program}    x := add(1, ")), Some(add.clone()));
    // nested calls and the brackets of an index
    let nested = format!("{program}    a := [1, 2]\n    x := add(add(1, 2), a[0");
    assert_eq!(client.signature_at_end(&main, 3, &nested).map(|(_, p)| p), Some("i32 b".into()));
    let method = format!("{program}    q := p.scaled(");
    assert_eq!(client.signature_at_end(&main, 4, &method), Some(("i32 .scaled(i32 k, i32 m)".into(), "i32 k".into())));
    let constructor = format!("{program}    r := Point(1, ");
    assert_eq!(client.signature_at_end(&main, 5, &constructor).map(|(_, p)| p), Some("i32 y".into()));
    // a complete call, checked
    let complete = format!("{program}    return add(1, 2) as u8\n}}\n");
    let before_two = &complete[..complete.rfind("2)").unwrap()];
    client.change(&main, 6, &complete);
    let line = before_two.matches('\n').count();
    let character = before_two.rsplit('\n').next().unwrap().len();
    let params = json!({ "textDocument": { "uri": main }, "position": { "line": line, "character": character } });
    let help = client.request("textDocument/signatureHelp", params);
    assert_eq!((help["signatures"][0]["label"].clone(), help["activeParameter"].clone()), (json!(add.0), json!(1)));
    // outside of calls
    assert_eq!(client.signature_at_end(&main, 7, &format!("{program}    x := 1")), None);
    client.shutdown();
}

#[test]
fn signature_help_shows_the_constructors_of_structs_and_enums() {
    let main = uri(&workspace("signature_help_ctors").join("main.oof"));
    let program = "@copy struct Point(i32 x, i32 y)\nimpl Point {\n    Self init(i32 v) { Self(v, v) }\n}\n\
                   @copy enum Level(Low, High(u8 v))\nimpl Level {\n    Self init(u8 v, u1 strict) { Self::High(v) }\n}\n\
                   u8 main() {\n";
    let mut client = Client::start();
    client.open(&main, program);
    // the first signature that takes the argument at the position: the field-wise constructor
    let point = format!("{program}    p := Point(1, ");
    assert_eq!(client.signature_at_end(&main, 2, &point), Some(("@copy struct Point(i32 x, i32 y)".into(), "i32 y".into())));
    let level = format!("{program}    l := Level(1, ");
    assert_eq!(client.signature_at_end(&main, 3, &level), Some(("Level init(u8 v, u1 strict)".into(), "u1 strict".into())));
    client.shutdown();
}

#[test]
fn conversions_into_extension_types_have_signature_help_completion_and_tokens() {
    let main = uri(&workspace("ext_constructor").join("main.oof"));
    let program = "ext u64 as Meters\n@copy struct Point(i32 x, i32 y)\nuse Point as Dot\next Point as Spot\nu8 main() {\n";
    let mut client = Client::start();
    client.open(&main, program);
    let call = format!("{program}    m := Meters(");
    assert_eq!(client.signature_at_end(&main, 2, &call), Some(("Meters(u64 value)".into(), "u64 value".into())));
    for (version, name) in [(3, "Dot"), (4, "Spot")] {
        let call = format!("{program}    d := {name}(1, ");
        let point = Some(("@copy struct Point(i32 x, i32 y)".to_string(), "i32 y".to_string()));
        assert_eq!(client.signature_at_end(&main, version, &call), point);
    }
    // the parentheses are inserted where a value is written, not where a type is
    let mut inserted = |version: i32, text: &str| {
        client.change(&main, version, text);
        let line = text.matches('\n').count();
        let character = text.rsplit('\n').next().unwrap().len();
        let params = json!({ "textDocument": { "uri": main }, "position": { "line": line, "character": character } });
        let items = client.request("textDocument/completion", params);
        let item = items.as_array().unwrap().iter().find(|i| i["label"] == "Meters").unwrap().clone();
        item["insertText"].as_str().map(str::to_string)
    };
    assert_eq!(inserted(5, &format!("{program}    m := Me")), Some("Meters($1)".into()));
    assert_eq!(inserted(6, &format!("{program}    Me")), None);
    assert_eq!(inserted(7, &format!("{program}    m := 5 as Me")), None);
    let text = format!("{program}    m := Meters(5)\n    discard m\n    0\n}}\n");
    client.change(&main, 8, &text);
    assert!(client.hover(&main, &text, "Meters", 1).unwrap().contains("ext u64 as Meters"));
    let tokens = semantic_tokens(&mut client, &main, &text);
    let kinds: Vec<_> = tokens.iter().filter(|(t, _, _)| t == "Meters").map(|(_, kind, _)| kind.clone()).collect();
    assert!(kinds.len() == 2 && kinds[0] == kinds[1], "{kinds:?}");
    client.shutdown();
}

/// The edits of a workspace edit as `(uri, start position, new text)`, sorted.
fn edits(edit: &Value) -> Vec<(String, Value, String)> {
    let mut out = Vec::new();
    for (uri, edits) in edit["changes"].as_object().unwrap() {
        for e in edits.as_array().unwrap() {
            out.push((uri.clone(), e["range"]["start"].clone(), e["newText"].as_str().unwrap().to_string()));
        }
    }
    out.sort_by_key(|(uri, start, _)| (uri.clone(), start["line"].as_u64(), start["character"].as_u64()));
    out
}

#[test]
fn rename_changes_every_occurrence_in_the_program() {
    let dir = workspace("rename");
    let util_text = "@copy pub struct Cell(pub u8 v)\npub trait Get {\n    u8 .get()\n}\nimpl Get for Cell {\n    \
                     u8 .get() { this.v }\n}\npub u8 answer(u8 base) {\n    return base + 1\n}\n";
    std::fs::write(dir.join("util.oof"), util_text).unwrap();
    let (main, util) = (uri(&dir.join("main.oof")), uri(&dir.join("util.oof")));
    let text = "use .util\nuse .util::{Cell, Get}\n\nu8 main() {\n    x := util::answer(1)\n    c := Cell(v: x)\n    \
                return util::answer(c.v) + c.get() + x\n}\n";
    let mut client = Client::start();
    client.open(&main, text);
    let rename = |needle: &str, n: usize, new_name: &str| {
        let mut params = at(&main, text, needle, n);
        params["newName"] = json!(new_name);
        params
    };
    // a local
    let params = rename("x", 1, "y");
    let found = edits(&client.request("textDocument/rename", params));
    let expected: Vec<_> = (0..3).map(|n| (main.clone(), position(text, "x", n), "y".to_string())).collect();
    assert_eq!(found, expected);
    // a function, across modules
    let params = rename("answer", 0, "reply");
    let found = edits(&client.request("textDocument/rename", params));
    let expected = vec![
        (main.clone(), position(text, "answer", 0), "reply".to_string()),
        (main.clone(), position(text, "answer", 1), "reply".to_string()),
        (util.clone(), position(util_text, "answer", 0), "reply".to_string()),
    ];
    assert_eq!(found, expected);
    // a field: its uses and the names of named arguments
    let params = rename("v", 1, "value");
    let found: Vec<_> = edits(&client.request("textDocument/rename", params)).into_iter().map(|(u, p, _)| (u, p)).collect();
    let mut expected = vec![(main.clone(), position(text, "v:", 0)), (main.clone(), position(text, "v)", 0))];
    expected.extend([(util.clone(), position(util_text, "v)", 0)), (util.clone(), position(util_text, "v }", 0))]);
    assert_eq!(found, expected);
    // a trait method with its implementation
    let params = rename("get", 0, "fetch");
    let found: Vec<_> = edits(&client.request("textDocument/rename", params)).into_iter().map(|(u, p, _)| (u, p)).collect();
    let expected = vec![
        (main.clone(), position(text, "get", 0)),
        (util.clone(), position(util_text, "get", 0)),
        (util.clone(), position(util_text, "get", 1)),
    ];
    assert_eq!(found, expected);
    // prepareRename gives the range of the name
    let range = client.request("textDocument/prepareRename", at(&main, text, "answer", 1));
    assert_eq!(range["start"], position(text, "answer", 1), "{range}");
    client.shutdown();
}

#[test]
fn rename_refuses_names_that_cannot_change() {
    let dir = workspace("rename_refused");
    std::fs::write(dir.join("util.oof"), "pub u8 one() { 1 }\n").unwrap();
    let main = uri(&dir.join("main.oof"));
    let text = "use .util\n\nu8 main() {\n    mut a := 1u8\n    mut b := 2u8\n    swap(&mut a, &mut b)\n    return util::one()\n}\n";
    let mut client = Client::start();
    client.open(&main, text);
    let message = client.request_error("textDocument/prepareRename", at(&main, text, "swap", 0));
    assert_eq!(message, "`swap` is declared in the library shipped with the compiler (`std.prelude`), which cannot be changed");
    let message = client.request_error("textDocument/prepareRename", at(&main, text, "util::", 0));
    assert!(message.starts_with("modules are named by their files: rename the file `"), "{message}");
    for (new_name, reason) in [("while", "`while` is a keyword"), ("1st", "`1st` is not a name")] {
        let mut params = at(&main, text, "a :=", 0);
        params["newName"] = json!(new_name);
        let message = client.request_error("textDocument/rename", params);
        assert!(message.starts_with(reason), "{message}");
    }
    let message = client.request_error("textDocument/prepareRename", at(&main, text, "return", 0));
    assert_eq!(message, "there is no name to rename here");
    client.shutdown();
}

#[test]
fn completion_offers_only_the_methods_of_impls_covering_the_instance() {
    let main = uri(&workspace("completion_instances").join("main.oof"));
    let mut client = Client::start();
    let program = "@copy struct Node[T](T v)\nimpl Node[T] { T .get() { this.v } }\nimpl Node[u32] { u32 .twice() { this.v * 2 } }\n\
                   u8 main() {\n    a := Node(1u32)\n    b := Node(1i64)\n";
    let text = format!("{program}    x := a.\n    0\n}}\n");
    client.open(&main, &text);
    let items = client.completions_after(&main, &text, "a.", 0);
    assert!(items.iter().any(|i| i.starts_with("twice")), "{items:#?}");
    let text = format!("{program}    x := b.\n    0\n}}\n");
    client.change(&main, 2, &text);
    let items = client.completions_after(&main, &text, "b.", 0);
    assert!(items.iter().any(|i| i.starts_with("get")) && !items.iter().any(|i| i.starts_with("twice")), "{items:#?}");
}

#[test]
fn type_aliases_have_hover_completion_and_definitions() {
    let main = uri(&workspace("aliases").join("main.oof"));
    let text = "/// Text as a growable array.\nuse [char] as Text\nuse Text as Name\nuse [T] as List[T]\n\n\
                u64 count(&List[u64] xs) { xs.len }\n\nu8 main() {\n    Name n = new ['a']\n    t := n\n    Te\n    0\n}\n";
    let mut client = Client::start();
    client.open(&main, text);
    client.diagnostics(&main);
    // the alias with its expansion and docs
    let hover = client.hover(&main, text, "Text", 1).unwrap();
    assert!(hover.contains("use [char] as Text") && hover.contains("Text as a growable array."), "{hover}");
    let hover = client.hover(&main, text, "Name", 1).unwrap();
    assert!(hover.contains("use Text as Name // = [char]") && hover.contains("*type alias*"), "{hover}");
    // types are shown under the alias names of the module (the first by name if several fit)
    let local = client.hover(&main, text, "t :=", 0).unwrap();
    assert!(local.contains("Name t"), "{local}");
    let count = client.hover(&main, text, "count", 0).unwrap();
    assert!(count.contains("u64 count(&List[u64] xs)"), "{count}");
    // go to the declaration of the alias
    let definition = client.request("textDocument/definition", at(&main, text, "Text", 2));
    assert_eq!(definition["range"]["start"], position(text, "Text", 1), "{definition}");
    let items = client.completions_after(&main, text, "    Te", 0);
    assert!(items.contains(&"Text: use [char] as Text".to_string()), "{items:#?}");
    client.shutdown();
}

#[test]
fn ext_types_have_hover_and_definitions() {
    let main = uri(&workspace("exts").join("main.oof"));
    let text = "/// Lengths in meters.\next u64 as Meters\nimpl Meters { u1 .long() { *this > 1000 } }\n\n\
                u8 main() {\n    Meters d = 5\n    _x := d.long()\n    0\n}\n";
    let mut client = Client::start();
    client.open(&main, text);
    assert!(client.diagnostics(&main).is_empty());
    let hover = client.hover(&main, text, "Meters", 2).unwrap();
    assert!(hover.contains("ext u64 as Meters") && hover.contains("Lengths in meters."), "{hover}");
    let local = client.hover(&main, text, "d.long", 0).unwrap();
    assert!(local.contains("Meters d"), "{local}");
    let definition = client.request("textDocument/definition", at(&main, text, "long", 1));
    assert_eq!(definition["range"]["start"], position(text, "long", 0), "{definition}");
    client.shutdown();
}

#[test]
fn hover_and_signature_help_show_conditions() {
    let main = uri(&workspace("conditions").join("main.oof"));
    let program = "f32 div(f32 a, f32 b: b != 0) { a / b }\nu32 LIMIT: LIMIT > 1 = 4\nu8 main() {\n    u32 x: x > 2 = 5\n";
    let mut client = Client::start();
    client.open(&main, &format!("{program}    0\n}}\n"));
    client.diagnostics(&main);
    let text = format!("{program}    0\n}}\n");
    let div = client.hover(&main, &text, "div", 0).unwrap();
    assert!(div.contains("f32 div(f32 a, f32 b: b != 0)"), "{div}");
    let limit = client.hover(&main, &text, "LIMIT", 0).unwrap();
    assert!(limit.contains("u32 LIMIT: LIMIT > 1"), "{limit}");
    let x = client.hover(&main, &text, "x:", 0).unwrap();
    assert!(x.contains("u32 x: x > 2"), "{x}");
    let post = "u32 big(u32 a) ensure big >= a { a }\nu32 near(u32 a) assume near >= a { a }\nu8 main() { 0 }\n";
    let post_uri = uri(&workspace("postconditions").join("main.oof"));
    client.open(&post_uri, post);
    client.diagnostics(&post_uri);
    let big = client.hover(&post_uri, post, "big", 0).unwrap();
    assert!(big.contains("u32 big(u32 a) ensure big >= a"), "{big}");
    let near = client.hover(&post_uri, post, "near", 0).unwrap();
    assert!(near.contains("u32 near(u32 a) assume near >= a"), "{near}");
    let call = format!("{program}    y := div(1.0, ");
    let expected = Some(("f32 div(f32 a, f32 b: b != 0)".to_string(), "f32 b: b != 0".to_string()));
    assert_eq!(client.signature_at_end(&main, 2, &call), expected);
    client.shutdown();
}

/// Hover, completion and signature help show default values; a call that leaves an argument out gets no inlay hint for
/// it; the names in a default value have a hover and are found as references.
#[test]
fn default_values_are_shown_with_their_parameters() {
    let main = uri(&workspace("default_values").join("main.oof"));
    let program = "u32 STEP = 4\nstruct Celsius(f64 v)\nimpl Celsius { @implicit Self init(f64 d) { Self(v: d) } }\n\
                   u32 add(u32 a, u32 b = STEP, Celsius _c = 1.5) { a | b }\n\
                   @copy struct Point(u32 x = 0, u32 y: y < 9 = 1)\nu8 main() {\n";
    let text = format!("{program}    p := Point()\n    n := add(p.x)\n    n as u8\n}}\n");
    let mut client = Client::start_with(json!({ "inlayHints": { "implicitConversions": true, "types": false } }));
    client.open(&main, &text);
    assert_eq!(client.diagnostics(&main), Vec::<Value>::new());
    let add = client.hover(&main, &text, "add", 0).unwrap();
    assert!(add.contains("u32 add(u32 a, u32 b = STEP, Celsius _c = 1.5)"), "{add}");
    let point = client.hover(&main, &text, "Point", 0).unwrap();
    assert!(point.contains("struct Point(u32 x = 0, u32 y: y < 9 = 1)"), "{point}");
    let step = client.hover(&main, &text, "STEP", 1).unwrap();
    assert!(step.contains("u32 STEP"), "{step}");
    let hints = client.inlay_hints(&main, 11);
    assert!(hints.iter().all(|h| h["position"]["line"] != json!(7)), "nothing is written at the call: {hints:#?}");
    let items = client.completions_after(&main, &format!("{program}    ad\n    0\n}}\n"), "    ad", 0);
    assert!(items.contains(&"add: u32 add(u32 a, u32 b = STEP, Celsius _c = 1.5)".to_string()), "{items:#?}");
    let help = client.signature_at_end(&main, 2, &format!("{program}    n := add(1, "));
    let expected = ("u32 add(u32 a, u32 b = STEP, Celsius _c = 1.5)".to_string(), "u32 b = STEP".to_string());
    assert_eq!(help, Some(expected));
    client.shutdown();
}

/// Where an argument starts, completion offers the names of the parameters that no argument is for yet.
#[test]
fn completion_offers_the_names_of_the_parameters_left() {
    let main = uri(&workspace("named_arguments").join("main.oof"));
    let program = "u32 add(u32 a, u32 b = 1, u32 c: c < 9 = 2) { a + b + c }\n@copy struct Point(u32 x = 0, u32 y = 0)\n\
                   u8 main() {\n";
    let mut client = Client::start();
    client.open(&main, &format!("{program}    0\n}}\n"));
    let mut names = |version: i32, call: &str| -> Vec<String> {
        let text = format!("{program}    {call}");
        client.change(&main, version, &text);
        let items = client.completions_after(&main, &text, call, 0);
        items.into_iter().filter(|i| i.split_once(": ").is_some_and(|(name, _)| name.ends_with(':'))).collect()
    };
    assert_eq!(names(2, "add("), ["a:: u32 a", "b:: u32 b = 1", "c:: u32 c: c < 9 = 2"]);
    assert_eq!(names(3, "add(1, "), ["b:: u32 b = 1", "c:: u32 c: c < 9 = 2"]);
    assert_eq!(names(4, "add(1, c: 3, "), ["b:: u32 b = 1"]);
    assert_eq!(names(5, "p := Point(y: 1, "), ["x:: u32 x = 0"]);
    assert_eq!(names(6, "add(1 + "), Vec::<String>::new(), "no argument starts here");
    client.shutdown();
}

/// The hover of a variable shows its condition, at its declaration and at every use: the one of a parameter
/// is written in the signature, the one of a lambda's parameter comes from the function type.
#[test]
fn hover_shows_the_condition_of_every_kind_of_variable() {
    let main = uri(&workspace("hover_conditions").join("main.oof"));
    let text = "u32 LIMIT: LIMIT > 1 = 4\nsync u32 SHARED: SHARED < 90 = 7\n\
                @copy struct Span(u32 lo = 0, u32 hi: lo <= hi = 9)\n\
                impl Span {\n    u32 .scaled(mut u32 by: by > 2 = 3) { by |= 1\n this.hi / by }\n}\n\
                u32 half[T: Copy](T _t, u32 whole: whole > 5) { whole / 2 }\n\
                u32 foo(u32 x: x > 10) ensure foo >= 1 { y := x / 3\n if y > 1 { y } else { 1 } }\n\
                u32 call(fn u32 (u32 a: a > 3) f) { f(8) }\n\
                u8 main() {\n    mut u32 own: own < 50 = 5\n    own = 6\n    s := Span()\n    \
                n := call(v => v / 2) + lock SHARED as c { c }\n    \
                (foo(20) + half('c', 6) + s.scaled() + own + LIMIT + n) as u8\n}\n";
    let mut client = Client::start();
    client.open(&main, text);
    client.diagnostics(&main);
    let cases = [
        ("x: x", 0, "u32 x: x > 10\n"),
        ("x / 3", 0, "u32 x: x > 10\n"),
        ("by: by", 0, "mut u32 by: by > 2 = 3\n"),
        ("by }", 0, "mut u32 by: by > 2 = 3\n"),
        ("whole / 2", 0, "u32 whole: whole > 5\n"),
        ("v => v", 0, "u32 v: v > 3\n"),
        ("v / 2", 0, "u32 v: v > 3\n"),
        ("own:", 0, "mut u32 own: own < 50\n"),
        ("own +", 0, "mut u32 own: own < 50\n"),
        ("LIMIT + n", 0, "u32 LIMIT: LIMIT > 1\n"),
        ("SHARED as", 0, "sync u32 SHARED: SHARED < 90\n"),
        ("hi / by", 0, "u32 hi: lo <= hi"),
        ("foo(20", 0, "u32 foo(u32 x: x > 10) ensure foo >= 1\n"),
        ("this", 0, "&Span this\n"),
    ];
    for (needle, n, declaration) in cases {
        let hover = client.hover(&main, text, needle, n).unwrap_or_default();
        assert!(hover.contains(declaration), "{needle}: {hover}");
    }
    client.shutdown();
}

/// The condition is also shown while the function is not finished: here its value is still missing.
#[test]
fn hover_shows_the_condition_of_a_parameter_in_an_unfinished_function() {
    let main = uri(&workspace("hover_condition_unfinished").join("main.oof"));
    let text = "u32 foo(u32 x: x > 10) {\n    y := x * 3\n}\n";
    let mut client = Client::start();
    client.open(&main, text);
    client.diagnostics(&main);
    for needle in ["x: x", "x > 10", "x * 3"] {
        let hover = client.hover(&main, text, needle, 0).unwrap_or_default();
        assert!(hover.contains("```oof\nu32 x: x > 10\n```"), "{needle}: {hover}");
    }
    client.shutdown();
}

/// The names in a condition are uses of what they denote: hover, references and renaming include them.
#[test]
fn names_in_conditions_are_references() {
    let main = uri(&workspace("condition_references").join("main.oof"));
    let text = "@copy struct Span(u32 lo, u32 hi: lo <= hi)\n\
                impl Span {\n    u32 .plus(u32 k: k <= this.hi) ensure plus >= k { this.hi +| k }\n}\n\
                @copy struct Cell(Span span: span.lo > 1)\n\
                u32 foo(u32 x: x > 10) ensure foo >= x { x }\n\
                u8 main() {\n    u32 own: own < 50 = 5\n    s := Span(2, 3)\n    \
                (foo(20) + own + s.lo + s.plus(1) + Cell(s).span.lo) as u8\n}\n";
    let mut client = Client::start();
    client.open(&main, text);
    client.diagnostics(&main);
    let cases = [
        ("x > 10", "u32 x: x > 10"),
        ("x {", "u32 x: x > 10"),
        ("foo >=", "u32 foo(u32 x: x > 10) ensure foo >= x"),
        ("k <=", "u32 k: k <= this.hi"),
        ("this.hi)", "&Span this"),
        ("hi) ensure", "u32 hi: lo <= hi"),
        ("lo > 1", "u32 lo"),
        ("span.lo", "Span span: span.lo > 1"),
        ("plus >=", "u32 .plus(u32 k: k <= this.hi) ensure plus >= k"),
        ("lo <=", "u32 lo"),
        ("own <", "u32 own: own < 50"),
    ];
    for (needle, declaration) in cases {
        let hover = client.hover(&main, text, needle, 0).unwrap_or_default();
        assert!(hover.contains(&format!("```oof\n{declaration}\n")), "{needle}: {hover}");
    }
    let mut params = at(&main, text, "x }", 0);
    params["newName"] = json!("amount");
    let found: Vec<_> = edits(&client.request("textDocument/rename", params)).into_iter().map(|(_, p, _)| p).collect();
    assert_eq!(found, ["x: x", "x > 10", "x {", "x }"].map(|needle| position(text, needle, 0)));
    client.shutdown();
}

/// What the compiler provides has a hover like the declarations of the library: functions, members, types, module roots
/// and type parameters. Go to definition finds the declaration where there is one.
#[test]
fn names_of_the_compiler_have_hover() {
    let main = uri(&workspace("hover_builtins").join("main.oof"));
    let text = "use std.io\nuse std.thread\nuse std.fmt::{ Formatter }\nuse std.io::{ print }\n\
                struct P(u32 a)\nimpl Fmt for P {\n    \
                u0 .fmt(&mut Formatter f) { f.write(\"P\"); if f.alternate() { f.write(this.a) } }\n}\n\
                @copy enum E(A, B(u32 n))\nu32 risky() !E { oof::B(3) }\n\
                N first[N: Copy]([]N xs: xs.len > 0) { N y = xs[0]\n y }\n\
                u8 main() {\n    name := \"Ada\"\n    io::println(f\"hello {name}\")\n    print(\"x\")\n    \
                mut a := 1u32\n    mut b := 2u32\n    swap(&mut a, &mut b)\n    f := thread::spawn { 5u32 }\n    \
                j := f->join()\n    mut [u32] v = [1, 2]\n    v.push(3)\n    s := v.swap_remove(0)\n    \
                n := risky() catch e { io::println(e.trace())\n 0 }\n    if unlocked { v.push(first(v)) }\n    \
                discard (a, b, j, s, n, usize::MAX)\n    v.len as u8\n}\n";
    let mut client = Client::start();
    client.open(&main, text);
    let errors = client.diagnostics(&main).into_iter().filter(|d| d["severity"] == json!(1)).count();
    assert_eq!(errors, 0);
    let cases = [
        ("println(f", "u0 println[T: Fmt](T x)"),
        ("io::println", "module std.io"),
        ("std.io", "**`use std.m`**"),
        ("print }", "u0 print[T: Fmt](T x)"),
        ("print(\"x", "u0 print[T: Fmt](T x)"),
        ("write(\"P", "u0 mut.write[T: Fmt](T x)"),
        ("alternate", "u1 .alternate()"),
        ("swap(", "u0 swap[T](&mut T a, &mut T b)"),
        ("join", "T join(Future[T] f)"),
        ("push(3", "u0 mut.push(T x)"),
        ("swap_remove", "?T mut.swap_remove(usize i)"),
        ("trace", "ErrorTrace .trace()"),
        ("unlocked", "u1 unlocked"),
        ("len as", "usize len"),
        ("len > 0", "usize len"),
        ("B(3)", "E::B(u32 n)"),
        ("usize::", "**`usize`**"),
        ("u8 main", "A whole number from 0 to 255"),
        ("N first", "```oof\nN: Copy\n```\n\n*type parameter* of `first`"),
        ("N xs", "N: Copy"),
        ("N y", "N: Copy"),
    ];
    for (needle, expected) in cases {
        let hover = client.hover(&main, text, needle, 0).unwrap_or_default();
        assert!(hover.contains(expected), "{needle}: {hover}");
    }
    let println = client.hover(&main, text, "println(f", 0).unwrap();
    for part in ["standard output", "`Fmt`", "std.io"] {
        assert!(println.contains(part), "{part}: {println}");
    }
    let definition = client.request("textDocument/definition", at(&main, text, "N xs", 0));
    assert_eq!(definition["range"]["start"], position(text, "N: Copy", 0), "{definition}");
    client.shutdown();
}

/// Every name that a module of `std` offers in a `use` item has a hover.
#[test]
fn every_public_name_of_the_library_has_hover() {
    let main = uri(&workspace("hover_library").join("main.oof"));
    let mut client = Client::start();
    client.open(&main, "u8 main() { 0 }\n");
    let text = "use std.\nu8 main() { 0 }\n";
    client.change(&main, 2, text);
    let labels = |items: Vec<String>| -> Vec<String> {
        items.iter().map(|i| i.split(": ").next().unwrap().to_string()).collect()
    };
    let modules = labels(client.completions_after(&main, text, "use std.", 0));
    assert!(modules.len() > 20, "{modules:?}");
    let mut missing = Vec::new();
    for module in modules {
        let path = format!("use std.{module}::{{ ");
        let text = format!("{path}\nu8 main() {{ 0 }}\n");
        client.change(&main, 3, &text);
        let names = labels(client.completions_after(&main, &text, &path, 0));
        let text = format!("{path}{} }}\nu8 main() {{ 0 }}\n", names.join(", "));
        client.change(&main, 4, &text);
        let mut offset = path.len();
        for name in &names {
            let params = json!({ "textDocument": { "uri": main }, "position": { "line": 0, "character": offset } });
            if client.request("textDocument/hover", params).is_null() {
                missing.push(format!("std.{module}::{name}"));
            }
            offset += name.len() + 2;
        }
    }
    assert!(missing.is_empty(), "names without hover: {missing:?}");
    client.shutdown();
}

/// The signature help and the completion of a function of the compiler show the declaration that hover shows.
#[test]
fn functions_of_the_compiler_have_signature_help_and_completion() {
    let main = uri(&workspace("builtin_calls").join("main.oof"));
    let program = "use std.io\nu8 main() {\n    mut [u32] v = []\n    ";
    let mut client = Client::start();
    client.open(&main, &format!("{program}0\n}}\n"));
    for (version, (call, label)) in [
        ("io::println(", "u0 println[T: Fmt](T x)"),
        ("swap(", "u0 swap[T](&mut T a, &mut T b)"),
        ("v.push(", "u0 mut.push(T x)"),
    ]
    .into_iter()
    .enumerate()
    {
        let text = format!("{program}{call}\n    0\n}}\n");
        client.change(&main, version as i32 + 2, &text);
        let mut params = at(&main, &text, call, 0);
        params["position"]["character"] = json!(4 + call.len());
        let help = client.request("textDocument/signatureHelp", params);
        assert_eq!(help["signatures"][0]["label"], json!(label), "{help}");
    }
    let text = format!("{program}io::pri\n    0\n}}\n");
    client.change(&main, 9, &text);
    let println = client.completion_item(&main, &text, "io::pri", "println");
    assert_eq!(println["detail"], json!("u0 println[T: Fmt](T x)"));
    assert!(println["documentation"]["value"].as_str().unwrap().contains("standard output"), "{println}");
    client.shutdown();
}

/// Hover on a literal shows its type and the value that the program sees.
#[test]
fn literals_have_hover() {
    let main = uri(&workspace("hover_literals").join("main.oof"));
    let text = "use std.io\nu0 show([]char s) { io::println(s) }\nu8 main() {\n    show(\"123\")\n    \
                [char] own = \"a\\tb\"\n    u16 mask = 0xFF\n    small := -7\n    f32 ratio = 1_0.5\n    n := 42\n    \
                c := 'a'\n    io::println(f\"{n:>6} of {mask}\")\n    \
                discard (own, small, ratio, c)\n    0\n}\n";
    let mut client = Client::start();
    client.open(&main, text);
    client.diagnostics(&main);
    let cases = [
        ("\"123\"", "```oof\n&[char; 3]\n```\n\n*string literal*, 3 bytes, used as `[]char` here: `123`"),
        ("23\"", "*string literal*, 3 bytes, used as `[]char` here: `123`"),
        ("\"a\\tb\"", "3 bytes, used as `[char]` here: `a⇥b`\n\n`⇥` is a tab"),
        ("0xFF", "```oof\nu16\n```\n\n*integer literal*: 255, with the type that the context asks for"),
        ("7\n", "i32\n```\n\n*integer literal*, with the type of a literal where the context asks for no other"),
        ("1_0.5", "```oof\nf32\n```\n\n*floating point literal*: 10.5"),
        ("'a'", "code 97 (`0x61`, U+0061)"),
        (" of {", "*f-string*, a text with the values of 2 holes: `{n:>6} of {mask}`"),
        ("n:>6", "i32 n"),
        (">6", "at least 6 bytes wide, to the right"),
        ("{n", "Writes the value of type `i32` of `n` into the text."),
    ];
    for (needle, expected) in cases {
        let hover = client.hover(&main, text, needle, 0).unwrap_or_default();
        assert!(hover.contains(expected), "{needle}: {hover}");
    }
    let range = &client.request("textDocument/hover", at(&main, text, "23\"", 0))["range"];
    assert_eq!(range["start"], position(text, "\"123\"", 0), "the whole literal: {range}");
    client.shutdown();
}

/// Completion and the outline show conditions like hover does, also those of another module.
#[test]
fn completion_and_outline_show_conditions() {
    let dir = workspace("conditions_elsewhere");
    let util_text = "pub u32 LIMIT: LIMIT > 1 = 4\npub u32 half(u32 whole: whole > 5) {\n    whole / 2\n}\n";
    std::fs::write(dir.join("util.oof"), util_text).unwrap();
    let (main, util) = (uri(&dir.join("main.oof")), uri(&dir.join("util.oof")));
    let text = "use .util\n\nu32 foo(u32 x: x > 10) {\n    y := x * 3\n    y\n}\nu8 main() { (util::half(8) + util::LIMIT) as u8 }\n";
    let mut client = Client::start();
    client.open(&main, text);
    client.diagnostics(&main);
    let hover = client.hover(&main, text, "half", 0).unwrap();
    assert!(hover.contains("u32 half(u32 whole: whole > 5)\n"), "{hover}");
    let hover = client.hover(&main, text, "LIMIT", 0).unwrap();
    assert!(hover.contains("u32 LIMIT: LIMIT > 1"), "{hover}");
    let items = client.completions_after(&main, text, "    y", 1);
    assert!(items.contains(&"x: u32 x: x > 10".to_string()), "{items:#?}");
    let symbols = client.request("textDocument/documentSymbol", json!({ "textDocument": { "uri": main } }));
    assert_eq!(symbols[0]["detail"], json!("u32 foo(u32 x: x > 10)"), "{symbols}");
    client.open(&util, util_text);
    let hover = client.hover(&util, util_text, "whole / 2", 0).unwrap();
    assert!(hover.contains("u32 whole: whole > 5\n"), "{hover}");
    client.shutdown();
}

/// A declaration too long for a line is shown as the formatter would write it.
#[test]
fn hover_breaks_long_declarations_like_the_formatter() {
    let main = uri(&workspace("hover_long").join("main.oof"));
    let text = "u32 clamp(u32 value, u32 lowest_accepted: lowest_accepted <= highest_accepted, u32 highest_accepted: \
                highest_accepted < 1000, u32 step = 1) { value / step | lowest_accepted | highest_accepted }\n\
                u8 main() { clamp(1, 2, 3) as u8 }\n";
    let mut client = Client::start();
    client.open(&main, text);
    client.diagnostics(&main);
    let hover = client.hover(&main, text, "clamp", 1).unwrap();
    let expected = "u32 clamp(\n    u32 value,\n    u32 lowest_accepted: lowest_accepted <= highest_accepted,\n    \
                    u32 highest_accepted: highest_accepted < 1000,\n    u32 step = 1,\n)\n";
    assert!(hover.contains(expected), "{hover}");
    client.shutdown();
}

#[test]
fn tuple_elements_have_hover_completion_and_tokens() {
    let main = uri(&workspace("tuples").join("main.oof"));
    let text = "(u32, u1) divmod(u32 a, u32 b) { (a / b, a % b == 0) }\nu8 main() {\n    t := divmod(7, 2)\n    \
                n := t.0\n    m := ((1u8, 'c'), 2)\n    k := m.0.1\n    0\n}\n";
    let mut client = Client::start();
    client.open(&main, text);
    client.diagnostics(&main);
    let first = client.hover(&main, text, "0\n    m", 0).unwrap();
    assert!(first.contains("u32 0") && first.contains("*element* of `(u32, u1)`"), "{first}");
    let nested = client.hover(&main, text, "1\n    0", 0).unwrap();
    assert!(nested.contains("char 1") && nested.contains("`(u8, char)`"), "{nested}");
    let t = client.hover(&main, text, "t :=", 0).unwrap();
    assert!(t.contains("(u32, u1) t"), "{t}");
    let tokens = semantic_tokens(&mut client, &main, text);
    let properties = tokens.iter().filter(|(t, ty, _)| ty == "property" && t.chars().all(|c| c.is_ascii_digit()));
    assert_eq!(properties.count(), 3, "{tokens:?}");
    let edited = text.replace("n := t.0", "n := t.");
    client.change(&main, 2, &edited);
    let items = client.completions_after(&main, &edited, "t.", 0);
    assert!(items.contains(&"0: u32 0".to_string()) && items.contains(&"1: u1 1".to_string()), "{items:#?}");
    client.shutdown();
}

#[test]
fn tuple_elements_with_names_have_hover_completion_and_definitions() {
    let main = uri(&workspace("named_tuples").join("main.oof"));
    let text = "(u32 quotient, u32 rest) divide(u32 a) { (a, a) }\nu32 sum((u32 x, u32 y) p) { p.x + p.y }\nu8 main() {\n    \
                r := divide(7)\n    q := (left: 1u8, right: 2u8)\n    a := r.rest\n    b := q.right\n    c := r.0\n    0\n}\n";
    let mut client = Client::start();
    client.open(&main, text);
    client.diagnostics(&main);
    let rest = client.hover(&main, text, "rest\n", 0).unwrap();
    assert!(rest.contains("u32 rest") && rest.contains("*element 1* of `(u32 quotient, u32 rest)`"), "{rest}");
    // each name is defined where the type of the tuple was written: a result, a parameter, a value
    for (used, occurrence, declared) in [("rest\n", 0, "rest)"), ("y }", 0, "y)"), ("right\n", 0, "right:"), ("0\n", 0, "quotient,")] {
        let found = client.request("textDocument/definition", at(&main, text, used, occurrence));
        assert_eq!(found["range"]["start"], position(text, declared, 0), "{used}: {found:?}");
    }
    let message = client.request_error("textDocument/prepareRename", at(&main, text, "rest\n", 0));
    assert!(message.starts_with("the name of a tuple element is part of a type"), "{message}");
    let edited = text.replace("a := r.rest", "a := r.");
    client.change(&main, 2, &edited);
    let items = client.completions_after(&main, &edited, "a := r.", 0);
    assert!(items.contains(&"quotient: u32 quotient".to_string()) && items.contains(&"rest: u32 rest".to_string()), "{items:#?}");
    client.shutdown();
}

/// A method of a trait that the receiver's type implements but that is not imported: the error offers the import as
/// a quick fix, and completion after `.` offers the method with the import as an additional edit.
#[test]
fn methods_of_unimported_traits_come_with_their_import() {
    let main = uri(&workspace("trait_import").join("main.oof"));
    let text = "use std.hash\nu8 main() {\n    x := 5u8\n    h := x.hash_code()\n    0\n}\n";
    let mut client = Client::start();
    client.open(&main, text);
    let at = position(text, "hash_code", 0);
    let params = json!({ "textDocument": { "uri": main }, "range": { "start": at, "end": at }, "context": { "diagnostics": [] } });
    let actions = client.request("textDocument/codeAction", params);
    assert_eq!(actions[0]["title"], json!("Import the trait: `use std.hash::{ Hash }`"), "{actions:?}");
    let edit = &actions[0]["edit"]["changes"][&main][0];
    assert_eq!(edit["newText"], json!("\nuse std.hash::{ Hash }"));
    assert_eq!(edit["range"]["start"], json!({ "line": 0, "character": 12 }));
    let text = "use std.hash\nu8 main() {\n    x := 5u8\n    x.\n    0\n}\n";
    client.change(&main, 2, text);
    let at = position(text, "x.", 0);
    let at = json!({ "line": at["line"], "character": at["character"].as_u64().unwrap() + 2 });
    let result = client.request("textDocument/completion", json!({ "textDocument": { "uri": main }, "position": at }));
    let items = result.as_array().unwrap();
    let item = |label: &str| items.iter().find(|i| i["label"] == label).cloned().unwrap_or_else(|| panic!("{label}: {items:#?}"));
    let hash_code = item("hash_code");
    assert_eq!(hash_code["labelDetails"]["description"], json!("use std.hash::{ Hash }"));
    assert_eq!(hash_code["additionalTextEdits"][0]["newText"], json!("\nuse std.hash::{ Hash }"));
    // the type's own methods need no import
    assert!(item("count_ones")["additionalTextEdits"].is_null());
    client.shutdown();
}

/// D201: associated constants are constants, not functions: completion offers them as constants with their
/// declaration for the type named before `::` (the type substituted, the value folded), hover shows them for the
/// type they are named through, signature help ignores them and go to definition finds their declarations.
#[test]
fn associated_constants_are_shown_for_the_type_they_are_named_through() {
    let main = uri(&workspace("assoc_constants").join("main.oof"));
    let mut client = Client::start();
    let program = "use std.num\n@copy struct Point(i32 x, i32 y)\nimpl Point {\n    /// The largest coordinate.\n    \
                   pub i32 LIMIT = 100\n    pub i32 TWICE = Self::LIMIT * 2\n    pub Point ORIGIN = Point(0, 0)\n    \
                   pub Point origin() { Point(0, 0) }\n}\n\
                   u8 main() {\n    _a := u8::MAX\n    _b := Point::TWICE\n    _c := Point::ORIGIN\n";
    let complete = format!("{program}    0\n}}\n");
    client.open(&main, &complete);
    assert_eq!(client.diagnostics(&main), Vec::<Value>::new());
    // hover: the type and value of the use
    let max = client.hover(&main, &complete, "MAX", 0).unwrap();
    assert!(max.contains("u8 MAX = 255") && max.contains("*associated constant* of `u8`"), "{max}");
    assert!(max.contains("The largest value of the type") && !max.contains("MAX()"), "{max}");
    let twice = client.hover(&main, &complete, "TWICE", 1).unwrap();
    assert!(twice.contains("i32 TWICE = 200") && twice.contains("of `Point`"), "{twice}");
    let origin = client.hover(&main, &complete, "ORIGIN", 1).unwrap();
    assert!(origin.contains("Point ORIGIN = Point(0, 0)"), "{origin}");
    let limit = client.hover(&main, &complete, "LIMIT", 0).unwrap();
    assert!(limit.contains("i32 LIMIT = 100") && limit.contains("The largest coordinate."), "{limit}");
    // go to definition
    let (path, contents, start) = client.definition_in_file(&main, &complete, "MAX", 0);
    assert!(path.ends_with("std/num.oof"), "{}", path.display());
    assert_eq!(start, position(&contents, "MAX =", 0));
    let twice_def = client.request("textDocument/definition", at(&main, &complete, "TWICE", 1));
    assert_eq!(twice_def["range"]["start"], position(&complete, "TWICE", 0));

    // completion after `::`
    let items_after = |client: &mut Client, version: i32, line: &str| -> Vec<Value> {
        let text = format!("{program}{line}\n    0\n}}\n");
        client.change(&main, version, &text);
        let offset = text.find(line).unwrap() + line.len();
        let params = json!({ "textDocument": { "uri": main }, "position": {
            "line": text[..offset].matches('\n').count(), "character": text[..offset].rsplit('\n').next().unwrap().len() } });
        client.request("textDocument/completion", params).as_array().unwrap().clone()
    };
    let item = |items: &[Value], label: &str| -> Value {
        items.iter().find(|i| i["label"] == label).unwrap_or_else(|| panic!("no `{label}`: {items:?}")).clone()
    };
    let constant = json!(21);
    let items = items_after(&mut client, 2, "    q := u8::");
    for (label, detail) in [("MAX", "u8 MAX = 255"), ("MIN", "u8 MIN = 0"), ("BITS", "u32 BITS = 8")] {
        let i = item(&items, label);
        assert_eq!((&i["kind"], i["detail"].as_str().unwrap()), (&constant, detail), "{i}");
        assert!(i["insertText"].is_null() && i["insertTextFormat"].is_null(), "the name only: {i}");
        assert!(i["documentation"]["value"].as_str().unwrap().starts_with("*associated constant* of `u8`"), "{i}");
    }
    let parse = item(&items, "parse");
    assert_eq!(parse["kind"], json!(3), "{parse}");
    let items = items_after(&mut client, 3, "    q := i8::");
    assert_eq!(item(&items, "MIN")["detail"], json!("i8 MIN = -128"));
    let items = items_after(&mut client, 4, "    q := f32::");
    assert_eq!(item(&items, "MAX")["detail"], json!("f32 MAX = 3.4028235e38"));
    let items = items_after(&mut client, 5, "    q := Point::");
    for (label, detail) in [("LIMIT", "i32 LIMIT = 100"), ("TWICE", "i32 TWICE = 200"), ("ORIGIN", "Point ORIGIN = Point(0, 0)")] {
        let i = item(&items, label);
        assert_eq!((&i["kind"], i["detail"].as_str().unwrap()), (&constant, detail), "{i}");
        assert!(i["documentation"]["value"].as_str().unwrap().starts_with("*associated constant* of `Point`"), "{i}");
    }
    assert_eq!(item(&items, "origin")["kind"], json!(3));

    // no signature help for a constant written with parentheses
    assert_eq!(client.signature_at_end(&main, 6, &format!("{program}    q := Point::LIMIT(")), None);
    assert_eq!(client.signature_at_end(&main, 7, &format!("{program}    q := u8::MAX(")), None);
    client.shutdown();
}

/// D234: a union enum is an enum for the editor: its declaration is shown on hover, its variants are completed in
/// patterns and after `X::`, a variant named through it leads to the member's declaration, and its name is an enum
/// token.
#[test]
fn union_enums_have_hover_completion_definitions_and_tokens() {
    let main = uri(&workspace("union_enums").join("main.oof"));
    let text = "@copy enum ParseErr(Empty, Bad)\n@copy enum IoErr(Gone)\n/// Everything that can fail.\n\
                enum AppErr = ParseErr | IoErr\n\
                u32 f() !AppErr { oof AppErr::Gone }\n\
                u32 g() {\n    f() catch e {\n        match e {\n            G => 0,\n            _ => 1\n        }\n    }\n}\n\
                u8 main() {\n    AppErr a = AppErr::E\n    0\n}\n";
    let mut client = Client::start();
    client.open(&main, text);
    client.diagnostics(&main);
    let hover = client.hover(&main, text, "AppErr", 0).unwrap();
    assert!(hover.contains("enum AppErr = ParseErr | IoErr") && hover.contains("Everything that can fail."), "{hover}");
    let items = client.completions_after(&main, text, "            G", 0);
    let offered = |name: &str| items.iter().any(|i| i.starts_with(&format!("{name}: ")));
    assert!(offered("Gone") && offered("Empty"), "{items:#?}");
    let items = client.completions_after(&main, text, "AppErr::E", 0);
    assert!(items.iter().any(|i| i.starts_with("Empty: ")), "{items:#?}");
    // `AppErr::Gone` is the variant declared by `IoErr`
    let definition = client.request("textDocument/definition", at(&main, text, "Gone", 1));
    assert_eq!(definition["range"]["start"], position(text, "Gone", 0), "{definition}");
    let hover = client.hover(&main, text, "Gone", 1).unwrap();
    assert!(hover.contains("Gone"), "{hover}");
    let tokens = semantic_tokens(&mut client, &main, text);
    let kinds: Vec<&str> = tokens.iter().filter(|(t, _, _)| t == "AppErr").map(|(_, k, _)| k.as_str()).collect();
    assert!(kinds.len() >= 3 && kinds.iter().all(|k| *k == "enum"), "{tokens:?}");
    assert!(tokens.iter().any(|(t, k, _)| t == "Gone" && k == "enumMember"), "{tokens:?}");
    client.shutdown();
}

/// A program with `n` functions that keep a bounds check each, so that every version has diagnostics of its own and
/// its check takes a while.
fn checked_program(n: usize) -> String {
    let mut text = String::from("u8 main() { 0 }\n");
    for k in 0..n {
        text += &format!("@allow(unused_item)\nu32 f{k}([]u32 a, usize i) {{\n    mut u32 s = 0\n    for x in a {{\n        s = s +% x\n    }}\n    s +% a[i]\n}}\n");
    }
    text
}

impl Client {
    /// The diagnostics of every `publishDiagnostics` notification for `uri`: up to the first with `last` diagnostics,
    /// however long the check of a busy machine takes, and those that still follow until none arrived for `quiet`.
    fn publishes_through(&mut self, uri: &str, last: usize, quiet: Duration) -> Vec<Vec<Value>> {
        let mut publishes = vec![self.diagnostics(uri)];
        while publishes.last().is_some_and(|p| p.len() != last) {
            publishes.push(self.diagnostics(uri));
        }
        while let Ok(message) = self.messages.recv_timeout(quiet) {
            if message["method"] == json!("textDocument/publishDiagnostics") && message["params"]["uri"] == json!(uri) {
                publishes.push(message["params"]["diagnostics"].as_array().unwrap().clone());
            }
        }
        publishes
    }
}

/// The diagnostics that a server which is given `text` right away publishes for `uri`.
fn quiet_diagnostics(uri: &str, text: &str) -> Vec<Value> {
    let mut client = Client::start();
    client.open(uri, text);
    let diagnostics = client.diagnostics(uri);
    client.shutdown();
    diagnostics
}

/// A burst of edits within the delay of the diagnostics is checked once, for the last text, with the diagnostics of
/// a server that got the last text right away.
#[test]
fn a_burst_of_edits_is_checked_once() {
    let main = uri(&workspace("burst").join("main.oof"));
    let mut client = Client::start_with(json!({ "diagnostics": { "delay": 300 } }));
    client.open(&main, &checked_program(1));
    assert_eq!(client.diagnostics(&main).len(), 1);
    for k in 2..=11 {
        client.change(&main, k as i32, &checked_program(k));
    }
    let publishes = client.publishes_through(&main, 11, Duration::from_secs(2));
    assert_eq!(publishes.len(), 1, "{publishes:#?}");
    assert_eq!(publishes[0].len(), 11);
    assert_eq!(publishes[0], quiet_diagnostics(&main, &checked_program(11)));
    client.shutdown();
}

/// Without a delay, every edit starts a new check and cancels the check of the older text: the diagnostics of an
/// older text never follow those of a newer one, and the last ones are those of the last text.
#[test]
fn edits_cancel_the_check_of_older_texts() {
    let main = uri(&workspace("cancel").join("main.oof"));
    let mut client = Client::start_with(json!({ "diagnostics": { "delay": 0 } }));
    client.open(&main, &checked_program(200));
    assert_eq!(client.diagnostics(&main).len(), 200);
    for k in 1..=6 {
        client.change(&main, k + 1, &checked_program(200 + k as usize));
        thread::sleep(Duration::from_millis(20));
    }
    let publishes = client.publishes_through(&main, 206, Duration::from_secs(3));
    let counts: Vec<usize> = publishes.iter().map(Vec::len).collect();
    assert!(counts.is_sorted() && counts.last() == Some(&206), "{counts:?}");
    assert_eq!(publishes.last().unwrap(), &quiet_diagnostics(&main, &checked_program(206)));
    client.shutdown();
}

/// The diagnostics wait until the edits pause for the delay of the settings; requests are answered meanwhile.
#[test]
fn diagnostics_wait_for_a_pause_in_the_edits_but_requests_do_not() {
    let main = uri(&workspace("delay").join("main.oof"));
    let text = "u8 main() {\n    y := 1u32\n    0\n}\n";
    let delay = Duration::from_millis(1000);
    let mut client = Client::start_with(json!({ "diagnostics": { "delay": delay.as_millis() as u64 } }));
    client.open(&main, text);
    assert_eq!(client.diagnostics(&main).len(), 1, "the unused variable");
    let edited = "u8 main() {\n    y := 1u32\n    true\n}\n";
    let start = Instant::now();
    client.change(&main, 2, edited);
    let hover = client.hover(&main, edited, "y", 0).unwrap();
    let answered = start.elapsed();
    let diagnostics = client.diagnostics(&main);
    let published = start.elapsed();
    assert!(hover.contains("u32 y"), "{hover}");
    assert!(answered < delay, "the hover waited {answered:?}");
    assert!(published >= delay, "published after {published:?}");
    assert_eq!(diagnostics, quiet_diagnostics(&main, edited));
    client.shutdown();
}

const STALE_PROGRAM: &str = "u32 twice(u32 x) {\n    x * 2\n}\nu8 main() {\n    y := twice(3)\n    z := thrice(y)\n    \
    0\n}\nu32 thrice(u32 x) {\n    x * 3\n}\n";

/// Right after an edit, hover, completion and go to definition answer as for the edited text: from the last
/// analysis where the edit cannot have changed the answer, otherwise from the edited text.
#[test]
fn requests_right_after_an_edit_answer_for_the_edited_text() {
    let main = uri(&workspace("stale").join("main.oof"));
    let mut client = Client::start();
    client.open(&main, STALE_PROGRAM);
    client.diagnostics(&main);
    let mut version = 1;
    let mut edit = |client: &mut Client, text: &str| {
        version += 1;
        client.change(&main, version, text);
    };
    // an edit in a later function: `main` is answered as before
    let text = STALE_PROGRAM.replace("x * 3", "x * 4");
    edit(&mut client, &text);
    assert!(client.hover(&main, &text, "y", 0).unwrap().contains("u32 y"));
    let definition = client.request("textDocument/definition", at(&main, &text, "twice", 1));
    assert_eq!(definition["range"]["start"], position(&text, "twice", 0));
    // a line inserted before `thrice` moves its declaration
    let text = STALE_PROGRAM.replace("u32 thrice", "\nu32 thrice");
    edit(&mut client, &text);
    let definition = client.request("textDocument/definition", at(&main, &text, "thrice", 0));
    assert_eq!(definition["range"]["start"], position(&text, "thrice", 1));
    // an edit in `main` changes the type of `y` below it
    let text = STALE_PROGRAM.replace("twice(3)", "7u8");
    edit(&mut client, &text);
    assert!(client.hover(&main, &text, "y", 1).unwrap().contains("u8 y"));
    let items = client.completions_after(&main, &text, "thrice(y", 0);
    assert!(items.iter().any(|i| i.starts_with("y: ")), "{items:#?}");
    client.shutdown();
}

/// The tooltip of a lens says why the attribute holds: the loops, the removed checks and the calls of the function.
#[test]
fn code_lens_tooltips_give_reasons() {
    let text = "u32 twice(u32 n) { n *% 2 }\n\n\
                u32 total([]u32 xs) {\n    mut sum := 0u32\n    for i in 0..xs.len { sum +%= twice(xs[i]) }\n    sum\n}\n\n\
                u8 main() { total([1, 2]) as u8 }\n";
    let main = uri(&workspace("attribute_lens_reasons").join("main.oof"));
    let mut client = Client::start();
    client.open(&main, text);
    client.diagnostics(&main);
    let lenses = client.code_lenses(&main);
    let tooltip = |title: &str| {
        let lens = lenses.iter().find(|l| l["range"]["start"]["line"] == json!(2) && l["command"]["title"] == json!(title));
        lens.unwrap()["data"]["tooltip"].as_str().unwrap().to_string()
    };
    let halts = tooltip("@halts");
    assert!(halts.contains("Why: its loop is proven to end, and the functions it calls always end: twice."), "{halts}");
    let nopanic = tooltip("@nopanic");
    assert!(nopanic.contains("(1 runtime check is proven unnecessary), and the functions it calls never panic: twice."), "{nopanic}");
    client.shutdown();
}
