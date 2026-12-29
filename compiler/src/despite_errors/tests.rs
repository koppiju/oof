//! What shows for the intact functions of a program with errors: next to the errors of each pass, and that nothing
//! shows that the program without the errors does not have.

use std::collections::{BTreeMap, BTreeSet};
use std::path::PathBuf;

use super::*;
use crate::datastructures::capabilities::{Evidence, Inferred};
use crate::datastructures::dependencies::Dependencies;
use crate::datastructures::ir::ast::ItemKind;
use crate::datastructures::library::PreludeModules;
use crate::driver::{self, BackEnd, FrontEnd};
use crate::passes::resolver::Overlay;

const CONTENTS: report::Contents =
    report::Contents { explicit: false, assumptions: true, arithmetic: true, group_arithmetic: false };

/// What the compiler says about the module `main.oof` of a program.
#[derive(Debug, Default)]
struct Messages {
    errors: BTreeSet<String>,
    /// the errors found by [`check_rest`]
    further_errors: BTreeSet<String>,
    /// warnings and advice: the line and the text without the ids of the checks
    advice: BTreeSet<String>,
    inferred: BTreeMap<String, Inferred>,
}

/// `text` without what may differ although the same is said: the numbers of the checks (`B0002`), which count the checks
/// of a whole function, and the function that a wait for a lock names as an example of those that may hold it.
fn without_ids(text: &str) -> String {
    let text = match text.split_once("waits for a lock that `") {
        Some((_, holder)) => format!("this waits for a lock that {}", holder.split_once('`').map_or("", |(_, rest)| rest)),
        None => text.to_string(),
    };
    let is_id = |w: &str| w.len() == 5 && w.as_bytes()[0].is_ascii_alphabetic() && w[1..].bytes().all(|b| b.is_ascii_digit());
    text.split(' ').filter(|w| !is_id(w.trim_matches(|c: char| !c.is_alphanumeric()))).collect::<Vec<_>>().join(" ")
}

impl Messages {
    fn add(&mut self, program: &Program, diags: &[Diag]) {
        for d in diags.iter().filter(|d| d.module == program.root) {
            let source = &program.module(d.module).source;
            let line = source[..d.span.lo.min(source.len())].matches('\n').count() + 1;
            let message = format!("{line}: {}", without_ids(&d.msg));
            match d.severity {
                Severity::Error => self.errors.insert(message),
                _ => self.advice.insert(message),
            };
        }
    }

    fn add_findings(&mut self, program: &Program, findings: Findings) {
        let inferred = findings.inferred.iter().filter(|(f, _)| program.def(**f).module == program.root);
        for (f, i) in inferred {
            // (the number of proven checks is not stated next to errors)
            let evidence = Evidence { proven_checks: 0, ..i.evidence.clone() };
            self.inferred.insert(item_path(program, *f), Inferred { evidence, ..i.clone() });
        }
        self.add(program, &findings.advice());
    }
}

fn front_end(source: &str) -> FrontEnd {
    let path = PathBuf::from("main.oof");
    let mut sources = Overlay::default();
    sources.set(path.clone(), source.to_string());
    let options = Options::default();
    driver::front_end(&path, &Dependencies::default(), &sources, options.library, PreludeModules::All)
}

/// Checks the program `source`: what is reported, for a program with errors also what holds despite them.
fn messages(source: &str) -> Messages {
    let FrontEnd { program, typed, diags, follow_ups, .. } = front_end(source);
    let mut out = Messages::default();
    let Some(typed) = typed else { return out };
    let options = Options::default();
    let has_errors = |diags: &[Diag]| diags.iter().any(|d| d.severity == Severity::Error);
    let mut reported = diags;
    if !has_errors(&reported) {
        let mut copy = program.clone();
        match driver::back_end(&mut copy, typed.clone(), reported, options) {
            Ok(BackEnd { typed, mir, hbc, impure, warnings }) => {
                out.add(&copy, &warnings);
                out.add_findings(&copy, Findings::of(&copy, &typed, (mir, &hbc, &impure), CONTENTS, options));
                return out;
            }
            Err(diags) => reported = diags,
        }
    }
    out.add(&program, &reported);
    let rest = check_rest(&program, &typed, (&reported, &follow_ups), options, CONTENTS);
    let reported = out.errors.clone();
    out.add(&program, &rest.diags);
    out.further_errors = out.errors.difference(&reported).cloned().collect();
    if let Some(intact) = rest.intact {
        out.add_findings(&program, intact.findings);
    }
    out
}

/// Functions with one warning and one check each, none of which refers to the others.
const INTACT: &str = "u32 first([]u32 xs) { xs[0] }
u32 unused_inside(u32 n) {
    k := 3
    n
}
";

/// The errors of `broken` next to the functions of [`INTACT`], which keep their warning and their check.
fn errors_beside_advice(broken: &str) -> Vec<String> {
    let found = messages(&format!("{INTACT}{broken}\nu8 main() {{ 0 }}\n"));
    for (line, text) in [("1: ", "index into `xs`"), ("3: ", "the variable `k` is never used")] {
        assert!(found.advice.iter().any(|m| m.starts_with(line) && m.contains(text)), "{broken}: {found:#?}");
    }
    assert!(found.inferred.contains_key("first") && found.inferred.contains_key("unused_inside"), "{broken}: {found:#?}");
    found.errors.into_iter().collect()
}

#[test]
fn the_errors_of_every_pass_keep_the_advice_for_the_intact_functions() {
    for (pass, broken) in [
        ("parser", "u32 broken(u32 n) { n + }"),
        ("names", "u32 broken(u32 n) { missing(n) }"),
        ("types", "u32 broken(u32 n) { if n > 3 { } }"),
        ("moves", "usize broken([u32] xs) { ys := xs\n xs.len }"),
        ("borrows", "u32 broken() { mut [u32] xs = [1]\n x := &xs[0]\n xs.push(2)\n *x }"),
        ("conditions", "u32 broken(u32 n) ensure broken > n { n }"),
        ("capabilities", "@nopanic\nu32 broken([]u32 ys) { ys[0] }"),
    ] {
        assert!(!errors_beside_advice(broken).is_empty(), "{pass}: no error in {broken}");
    }
}

/// The advice for the program `source` with an error.
fn advice(source: &str) -> Vec<String> {
    let found = messages(source);
    assert!(!found.errors.is_empty(), "{source}");
    found.advice.into_iter().collect()
}

#[test]
fn names_in_broken_code_count_as_used() {
    for broken in ["u32 broken() { helper(1) + max(missing, 2) }", "u32 broken() { helper(1) + max( }"] {
        let source = format!("use std.math::max\nu32 helper(u32 n) {{ n }}\nu32 spare() {{ 1 }}\n{broken}\nu8 main() {{ 0 }}\n");
        let unused: Vec<String> = advice(&source).into_iter().filter(|m| m.contains("never used")).collect();
        assert!(unused.iter().any(|m| m.contains("`spare`")), "{unused:?}");
        assert!(!unused.iter().any(|m| m.contains("`helper`") || m.contains("`max`")), "{unused:?}");
    }
}

#[test]
fn functions_that_depend_on_broken_ones_show_no_advice() {
    let source = "u32 broken(u32 n) { missing }
u32 direct([]u32 xs) { broken(1) +% xs[0] }
u32 indirect([]u32 xs) { direct(xs) +% xs[0] }
u32 by_value([]u32 xs) { fn u32 (u32) f = broken\n f(1) +% xs[0] }
u32 intact([]u32 xs) { xs[0] }
u8 main() { 0 }
";
    let checks: Vec<String> = advice(source).into_iter().filter(|m| m.contains("index into")).collect();
    assert_eq!(checks.len(), 1, "{checks:?}");
    assert!(checks[0].contains("`intact`"), "{checks:?}");
}

#[test]
fn waits_for_locks_name_no_function_that_depends_on_a_broken_one() {
    let waits = |step: &str| {
        let source = format!("use std.thread
struct Counter(u32 n)
u32 step() {{ {step} }}
u0 holder(&mut sync Counter c) {{
    mut u32 i = 0
    lock *c as mut d {{
        while i < 10 {{ i += step() }}
        d.n = i
    }}
}}
u0 waiter(&mut sync Counter c) {{ lock *c as mut d {{ d.n = 1 }} }}
u8 main() {{
    sync c := Counter(0)
    tasks := for h in [holder, waiter] {{ thread::spawn h(&mut c) }}
    for t in tasks {{ t->join() }}
    0
}}
");
        messages(&source).advice.iter().any(|m| m.starts_with("11: this waits for a lock"))
    };
    assert!(waits("1"));
    assert!(!waits("missing; 1"));
}

#[test]
fn errors_outside_of_functions_leave_no_advice() {
    let checks = |broken: &str| advice(&format!("{INTACT}{broken}\nu8 main() {{ 0 }}\n")).iter().any(|m| m.contains("index into"));
    assert!(!checks("struct S(Missing m)"));
    assert!(!checks("Missing g = 1"));
}

/// Errors of the passes in a line of code, for the start of a function's body.
const BREAKS: [&str; 6] = [
    "undefined_name;",
    "_broken := 1u8 + true;",
    "_broken := ) ;",
    "_moved := new [u8]; _once := _moved; _twice := _moved;",
    "ensure 1 > 2;",
    "mut [u32] _broken = [1]; _link := &_broken[0]; _broken.push(2); _value := *_link;",
];

/// The offsets behind the opening braces of the functions of the module `main.oof`.
fn bodies(source: &str) -> Vec<usize> {
    let program = front_end(source).program;
    let mut items: Vec<_> = program.module(program.root).ast.items.iter().collect();
    let mut out = Vec::new();
    while let Some(item) = items.pop() {
        match &item.kind {
            ItemKind::Impl(i) if !i.provided => items.extend(&i.items),
            ItemKind::Trait(t) => items.extend(&t.items),
            ItemKind::Fn(f) => {
                // (the code of generators lies behind the source)
                let brace = f.body.as_ref().map(|b| b.span.lo).filter(|lo| source.get(*lo..).is_some_and(|s| s.starts_with('{')));
                out.extend(brace.map(|lo| lo + 1));
            }
            _ => {}
        }
    }
    out.sort();
    out
}

/// The test programs of a single module, by name.
fn test_programs() -> Vec<(String, String)> {
    let dir = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/programs");
    let files = std::fs::read_dir(dir).unwrap().map(|e| e.unwrap().path()).filter(|p| p.extension().is_some_and(|e| e == "oof"));
    let mut out: Vec<(String, String)> =
        files.map(|p| (p.file_name().unwrap().to_string_lossy().into_owned(), std::fs::read_to_string(&p).unwrap())).collect();
    out.sort();
    out
}

/// The FNV-1a hash of a name, written out so that it is the same in every version of the standard library.
fn fnv1a(name: &str) -> usize {
    let hash = name.bytes().fold(0xcbf2_9ce4_8422_2325u64, |h, b| (h ^ u64::from(b)).wrapping_mul(0x100_0000_01b3));
    hash as usize
}

/// Breaks one function of a test program after the other in every way of [`BREAKS`]: what is said about the program
/// then is also said about the intact one. Every program of the sample (`OOF_DESPITE_ERRORS=k/n`: the programs whose
/// name has the hash `k` modulo `n`) is broken at places chosen by the hash too, so that a new program changes
/// nothing for the others.
#[test]
fn nothing_shows_that_the_intact_program_does_not_have() {
    let sample = std::env::var("OOF_DESPITE_ERRORS").unwrap_or("7/40".to_string());
    let (k, n) = sample.split_once('/').expect("k/n");
    let (k, n): (usize, usize) = (k.parse().unwrap(), n.parse().unwrap());
    let (mut wrong, mut expected, mut shown) = (Vec::new(), 0, 0);
    let programs = test_programs().into_iter().map(|(name, source)| (fnv1a(&name), name, source));
    for (hash, name, source) in programs.filter(|(hash, ..)| hash % n == k) {
        let intact = messages(&source);
        let bodies = bodies(&source);
        if !intact.errors.is_empty() || bodies.is_empty() {
            continue;
        }
        for (b, error) in BREAKS.iter().enumerate() {
            let at = bodies[(hash / n + b * 7) % bodies.len()];
            let found = messages(&format!("{} {error}{}", &source[..at], &source[at..]));
            if found.errors.is_empty() {
                continue; // (the body is not compiled: a test, or a generic function without instances)
            }
            let line = source[..at].matches('\n').count() + 1;
            expected += intact.advice.len();
            shown += found.advice.intersection(&intact.advice).count();
            let extra = found.advice.difference(&intact.advice).map(|m| format!("advice {m}"));
            let inferred = found.inferred.iter().filter(|(f, i)| intact.inferred.get(*f) != Some(i));
            let inferred = inferred.map(|(f, i)| format!("inferred for {f}: {i:?}, not {:?}", intact.inferred.get(f)));
            // (the errors reported first are those of the pass itself, which may follow from each other)
            let errors = found.further_errors.iter().filter(|m| !m.starts_with(&format!("{line}: "))).map(|m| format!("error {m}"));
            let messages: Vec<String> = extra.chain(inferred).chain(errors).collect();
            if !messages.is_empty() {
                wrong.push(format!("{name}:{line} with `{error}`:\n  {}", messages.join("\n  ")));
            }
        }
    }
    eprintln!("{shown} of {expected} warnings and pieces of advice shown");
    assert!(wrong.is_empty(), "{} wrong:\n{}", wrong.len(), wrong.join("\n"));
    // The errors don't suppress the advice altogether. (Much of it lies in the broken functions and in `main`, which
    // calls them; the default sample shows a typical share.)
    assert!(6 * shown > expected, "only {shown} of {expected} warnings and pieces of advice");
}
