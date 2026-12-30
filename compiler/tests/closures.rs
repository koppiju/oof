//! Closures (D169): how lambda lifting captures the locals of the enclosing code, how closure specialization turns
//! closures into direct calls and instances, and the errors for closures that escape (with a snapshot of a rendered
//! error; set `UPDATE_SNAPSHOTS=1` to rewrite it).

use std::path::Path;

use oof::datastructures::types::display::ItemName;
use oof::datastructures::ir::hir::{Body, ExprKind};
use oof::datastructures::types::def::DefId;
use oof::datastructures::types::display::render_ty;
use oof::datastructures::types::sigs::Typed;
use oof::datastructures::types::ty::TyKind;
use oof::passes::mir_build;
use oof::passes::resolver::{Program, load_source};
use oof::passes::type_checker::check_program;
use oof::utils::diag::{Diag, Diags};
use oof::utils::items::item_path;

/// The program `src` after lifting (lambdas, closures, contexts), with the errors of lifting.
fn lift(src: &str) -> (Program, Typed, Vec<Diag>) {
    let mut diags = Diags::default();
    let mut program = load_source(src, &mut diags);
    let mut typed = check_program(&program, &mut diags);
    assert!(!diags.has_errors(), "{:?}", diags.list);
    let errors = mir_build::lift(&mut program, &mut typed);
    (program, typed, errors)
}

/// The program `src` after lifting, which must succeed.
fn lift_ok(src: &str) -> (Program, Typed) {
    let (program, typed, errors) = lift(src);
    assert!(errors.is_empty(), "{errors:?}");
    (program, typed)
}

/// The function named `path` (as in the report, e.g. `main::lambda#1`) and its body.
fn function<'t>(program: &Program, typed: &'t Typed, path: &str) -> (DefId, &'t Body) {
    let (def, body) = typed.bodies.iter().find(|(d, _)| item_path(program, **d) == path).unwrap_or_else(|| {
        let names: Vec<String> = typed.bodies.keys().map(|d| item_path(program, *d)).collect();
        panic!("no function `{path}` among {names:?}")
    });
    (*def, body)
}

/// The parameter types of the function `path`, as written in the source.
fn param_types(program: &Program, typed: &Typed, path: &str) -> Vec<String> {
    let (def, _) = function(program, typed, path);
    let name = |d: DefId| ItemName::of(program.def(d).name.as_str());
    typed.fns[&def].params.iter().map(|p| render_ty(p.ty, &mut |t| typed.types.kind(t).clone(), &name)).collect()
}

/// The functions that `path` calls directly, by name.
fn direct_calls(program: &Program, typed: &Typed, path: &str) -> Vec<String> {
    let (_, body) = function(program, typed, path);
    let callees = body.exprs.iter().filter_map(|e| match e.kind {
        ExprKind::Call { callee, .. } => Some(item_path(program, callee)),
        _ => None,
    });
    let mut names: Vec<String> = callees.filter(|n| !n.starts_with("std") && !n.starts_with("io")).collect();
    names.sort();
    names
}

/// The labels of `d` as `line: text`.
fn labels(src: &str, d: &Diag) -> Vec<String> {
    let line = |lo: usize| src[..lo].matches('\n').count() + 1;
    d.labels.iter().map(|l| format!("{}: {}", line(l.span.lo), l.msg)).collect()
}

const EACH: &str = "u0 each([]u32 xs, fn u0 (u32) f) {\n for x in xs { f(x) }\n}\n";

/// A read captures by link, a write by mutable link (also of a copy value), an immutable number by copy, a moved
/// value by move; the captures follow the lambda's own parameters.
#[test]
fn captures_follow_the_uses() {
    let src = "struct Item(u32 v)\nu0 take(*Item i) { }\n\
               u8 main() {\n k := 2u32\n mut n := 0u32\n s := [1u32]\n it := new Item(1)\n \
               f := (u32 x) => { n += x + k + s[0]\n take(it) }\n f(1)\n 0\n}";
    let (program, typed) = lift_ok(src);
    assert_eq!(param_types(&program, &typed, "main::lambda#1"), vec!["u32", "u32", "&mut u32", "&[u32; 1]", "*mut Item"]);
}

/// What a shared link reaches is frozen, also behind the mutable links stored there. So a variable is captured by
/// mutable link if the lambda writes through a link stored in it, or copies a mutable link out of it; one that the
/// lambda only reads, also behind its links, is captured by shared link.
#[test]
fn writes_through_stored_links_capture_mutably() {
    let types = "enum K(A(&mut [u32] xs), B)\nstruct H(&mut [u32] r)\nstruct G(&mut H h)\nstruct O(?&mut [u32] o)\n\
                 struct P([]mut u32 part)\n                 u0 change(&mut [u32] xs) { xs.push(1) }\nu32 first([]u32 xs) { xs[0] }\n";
    let captured = |decls: &str, uses: &str| {
        let src = format!(
            "{types}u8 main() {{\n mut l := [1u32, 2]\n mut [u32] v = [3]\n {decls}\n f := () => {{ {uses} }}\n f()\n 0\n}}"
        );
        let (program, typed) = lift_ok(&src);
        param_types(&program, &typed, "main::lambda#1").join(", ")
    };
    let h = "h := H(&mut v)";
    let g = "mut h0 := H(&mut v)\n g := G(&mut h0)";
    for (decls, uses, param) in [
        (h, "h.r.push(1)", "&mut H"),
        (h, "discard h.r.pop()", "&mut H"),
        (h, "h.r[0] = 1", "&mut H"),
        (h, "*h.r = new [u32]", "&mut H"),
        (h, "r := h.r\n r.push(1)", "&mut H"),
        (h, "change(h.r)", "&mut H"),
        (h, "discard h.r.len", "&H"),
        (h, "discard h.r[0]", "&H"),
        (h, "discard first(&*h.r)", "&H"),
        (g, "g.h.r.push(1)", "&mut G"),
        (g, "discard g.h.r.len", "&G"),
        ("o := O(some(&mut v))", "if some(r) = o.o { r.push(1) }", "&mut O"),
        ("k := K::A(&mut v)", "match k { K::A(r) => { r.push(1) }\n K::B => {} }", "&mut K"),
        ("ls := [&mut v]", "ls[0].push(1)", "&mut [&mut [u32]; 1]"),
        ("ls := [&mut v]", "for l in ls { l.push(1) }", "&mut [&mut [u32]; 1]"),
        ("p := P(&mut l)", "for &mut x in p.part { *x = 0 }", "&mut P"),
        ("p := P(&mut l)", "for x in p.part { discard x }", "&P"),
        ("mut r := &mut v", "r.push(1)", "&mut &mut [u32]"),
        ("mut r := &mut v", "discard r.len", "&&mut [u32]"),
        ("r := &mut v", "r.push(1)", "&mut [u32]"),
        ("[]mut u32 s = &mut l", "s[0] = 1", "&mut []mut u32"),
        ("[]mut u32 s = &mut l", "discard s[0]", "&[]mut u32"),
    ] {
        assert_eq!(captured(decls, uses), param, "{decls} / {uses}");
    }
}

/// Calls of closures become direct calls of the lifted functions; a function a closure is passed to is specialized
/// for it, and recursive calls passing the parameter on use the same instance.
#[test]
fn closures_become_direct_calls_and_instances() {
    let src = format!(
        "{EACH}u0 down(u32 k, fn u0 (u32) f) {{\n if k == 0 {{ return }}\n f(k)\n down(k - 1, f)\n}}\n\
         u8 main() {{\n mut n := 0u32\n inc := () => n += 1\n inc()\n each(&[1u32, 2], (x) => n += x)\n \
         down(3, (x) => n += x)\n 0\n}}"
    );
    let (program, typed) = lift_ok(&src);
    let main = direct_calls(&program, &typed, "main");
    assert_eq!(main, vec!["down[main::lambda#3]", "each[main::lambda#2]", "main::lambda#1"]);
    assert_eq!(direct_calls(&program, &typed, "down[main::lambda#3]"), vec!["down[main::lambda#3]", "main::lambda#3"]);
    // the closure parameter is an empty `u0` parameter, the captures are appended
    assert_eq!(param_types(&program, &typed, "each[main::lambda#2]"), vec!["[]u32", "u0", "&mut u32"]);
    let no_closures = typed.bodies.values().all(|b| b.exprs.iter().all(|e| !matches!(e.kind, ExprKind::Closure { .. })));
    assert!(no_closures, "every closure is specialized away");
    let (_, main_body) = function(&program, &typed, "main");
    assert!(!main_body.exprs.iter().any(|e| matches!(e.kind, ExprKind::CallIndirect { .. })));
}

/// A closure that captures a closure, and a function that wraps its closure parameter in a closure of its own,
/// make instances for the nested closures.
#[test]
fn nested_closures_are_specialized_too() {
    let src = format!(
        "{EACH}u0 scaled([]u32 xs, fn u0 (u32) f) {{\n each(xs, (x) => f(x * 10))\n}}\n\
         u8 main() {{\n mut n := 0u32\n add := (u32 x) => n += x\n twice := (u32 x) => {{ add(x)\n add(x) }}\n \
         twice(1)\n scaled(&[1u32], add)\n 0\n}}"
    );
    let (program, typed) = lift_ok(&src);
    assert_eq!(direct_calls(&program, &typed, "main"), vec!["main::lambda#2[main::lambda#1]", "scaled[main::lambda#1]"]);
    let scaled = direct_calls(&program, &typed, "scaled[main::lambda#1]");
    assert_eq!(scaled, vec!["each[scaled::lambda#1[main::lambda#1]]"]);
    // the nested closure's captures are flattened into the parameters of the instance
    assert_eq!(param_types(&program, &typed, "each[scaled::lambda#1[main::lambda#1]]"), vec!["[]u32", "u0", "&mut u32"]);
}

/// Every use of a closure other than calling it and passing it to a function with a body that only calls it or
/// passes it on is an error.
#[test]
fn escaping_closures_are_errors() {
    let msg = |src: &str| {
        let (_, _, errors) = lift(src);
        errors.into_iter().map(|d| d.msg).collect::<Vec<_>>()
    };
    let starts = |src: &str, prefix: &str| {
        let msgs = msg(src);
        assert!(msgs.iter().any(|m| m.starts_with(prefix)), "{prefix:?} not in {msgs:?}");
    };
    starts("fn u32 () make(u32 k) { () => k }\nu8 main() { 0 }", "a closure cannot be returned");
    starts("@copy struct H(fn u32 () f)\nu8 main() {\n k := 1u32\n h := H(() => k)\n 0\n}", "a closure cannot be stored");
    starts("u8 main() {\n k := 1u32\n mut f := () => k\n f() as u8\n}", "a closure cannot be stored in a `mut` variable");
    starts("u8 main() {\n k := 1u32\n f := if k > 0 { () => k } else { () => k + 1 }\n 0\n}", "a closure cannot be the value of a block");
    starts(
        "u0 run(fn u0 () f) { f() }\nu0 via(fn u0 (fn u0 ()) g) {\n mut n := 0u32\n g(() => n += 1)\n}\nu8 main() { via(run)\n 0 }",
        "a closure cannot be passed to a function pointer",
    );
    starts(
        "struct I(u32 v)\nu0 run(fn u0 () f) { f() }\nu8 main() {\n i := new I(1)\n run(() => { j := i })\n 0\n}",
        "a closure cannot be passed to `run`: it moves a captured value",
    );
    starts(
        "u0 wrap(u32 k, fn u0 (u32) f) {\n if k == 0 { f(0)\n return }\n wrap(k - 1, (x) => f(x + 1))\n}\nu8 main() { 0 }",
        "a closure cannot be passed to `wrap` here: it would be nested in more than 8 closures",
    );
}

/// An escape inside a function the closure was passed to labels the closure, what it captures and the call that
/// passed it.
#[test]
fn escapes_label_the_closure_and_the_calls() {
    let src = "@copy struct H(fn u0 () f)\nu0 keep(fn u0 () f) {\n h := H(f)\n}\n\
               u0 pass(fn u0 () f) { keep(f) }\nu8 main() {\n mut n := 0u32\n pass(() => n += 1)\n 0\n}";
    let (_, _, errors) = lift(src);
    let [d] = errors.as_slice() else { panic!("{errors:?}") };
    assert!(d.msg.starts_with("a closure cannot be stored"), "{}", d.msg);
    assert_eq!(labels(src, d), vec![
        "8: the closure is written here",
        "8: it captures `n` here",
        "8: the closure is passed to `pass` here",
        "5: the closure is passed to `keep` here",
    ]);
    assert!(d.notes.iter().any(|n| n.contains("D169")), "{:?}", d.notes);
}

/// The rendered error of a closure stored by the function it is passed to.
#[test]
fn escape_error_snapshot() {
    let out = std::process::Command::new(env!("CARGO_BIN_EXE_oofc"))
        .current_dir(env!("CARGO_MANIFEST_DIR"))
        .args(["check", "tests/programs/closures_escape_stored.oof", "--color=never"])
        .output()
        .expect("failed to run the compiler");
    let actual = String::from_utf8_lossy(&out.stderr);
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/snapshots/closures_escape_stored.errors");
    if std::env::var_os("UPDATE_SNAPSHOTS").is_some() {
        std::fs::write(&path, actual.as_bytes()).expect("write snapshot");
        return;
    }
    let expected = std::fs::read_to_string(&path).unwrap_or_default();
    assert!(actual == expected, "errors differ from {}\n--- expected\n{expected}\n--- actual\n{actual}", path.display());
}

/// A closure is never a function pointer at run time: no lifted lambda with captures is referred to as a value.
#[test]
fn closures_are_no_function_pointers() {
    let src = format!("{EACH}u8 main() {{\n mut n := 0u32\n each(&[1u32], (x) => n += x)\n 0\n}}");
    let (program, typed) = lift_ok(&src);
    let (lambda, _) = function(&program, &typed, "main::lambda#1");
    let referenced = typed.bodies.values().flat_map(|b| &b.exprs).any(|e| matches!(e.kind, ExprKind::FnRef { def, .. } if def == lambda));
    assert!(!referenced);
    let (_, each) = function(&program, &typed, "each[main::lambda#1]");
    let indirect = each.exprs.iter().any(|e| matches!(e.kind, ExprKind::CallIndirect { .. }));
    assert!(!indirect, "the instance calls the lifted lambda directly");
    assert!(matches!(typed.types.kind(typed.fns[&lambda].params[1].ty), TyKind::Link { mutable: true, .. }));
}

/// A variable holding a closure cannot be linked or assigned, also not by a lambda that uses it in place: the
/// closure would be reached through the link, where its captures are unknown (review probes h01–h04).
#[test]
fn closures_cannot_be_linked_or_assigned() {
    let msg = "a closure cannot be linked or assigned";
    let errors = |src: &str| lift(src).2.into_iter().map(|d| d.msg).collect::<Vec<_>>();
    let main = "u8 main() {\n mut x := 0u32\n g(() => x += 1)\n 0\n}";
    for g in [
        "u0 other() { }\nu0 g(mut fn u0 () f) {\n h := () => { f = other }\n h()\n f()\n}",
        "u0 g(mut fn u0 () f) {\n h := () => f()\n h()\n}",
        "u0 g(fn u0 () f) {\n h := () => {\n  r := &f\n  (*r)()\n }\n h()\n}",
        "u0 other() { }\nu0 g(mut fn u0 () f) {\n f = other\n f()\n}",
    ] {
        let found = errors(&format!("{g}\n{main}"));
        assert!(found.iter().any(|m| m.starts_with(msg)), "{g}: {found:?}");
    }
    // a link to a closure variable in the function that writes the closure
    let src = "u8 main() {\n mut x := 0u32\n f := () => x += 1\n h := () => {\n  r := &f\n  (*r)()\n }\n h()\n 0\n}";
    let found = errors(src);
    assert!(found.iter().any(|m| m.starts_with(msg)), "{found:?}");
}

/// A recursive function that wraps its closure parameter in several closures multiplies its instances; the cap on
/// instances reports it once instead of compiling for a long time (review probe d01).
#[test]
fn instances_are_capped() {
    let src = "u0 rec(u32 n, fn u0 () f) {\n if n == 0 { f()\n return }\n rec(n - 1, () => f())\n \
               rec(n - 1, () => { f()\n f() })\n rec(n - 1, () => { f()\n f()\n f() })\n}\n\
               u8 main() {\n mut x := 0u32\n rec(3, () => x += 1)\n 0\n}";
    let started = std::time::Instant::now();
    let (_, _, errors) = lift(src);
    let capped: Vec<&Diag> = errors.iter().filter(|d| d.msg.contains("more than 512 instances")).collect();
    assert_eq!(capped.len(), 1, "{errors:?}");
    assert!(!capped[0].labels.is_empty() && !capped[0].notes.is_empty());
    assert!(started.elapsed().as_secs() < 10, "specialization took {:?}", started.elapsed());
}

/// A function whose calls all became calls of instances is not compiled: it would only add checks to the report
/// (review probes p04b, e10). Recursive functions and their lambdas go together; public functions stay.
#[test]
fn replaced_originals_are_dropped() {
    let src = "u0 walk(u32 n, fn u0 (u32) visit) {\n if n == 0 { return }\n visit(n)\n walk(n - 1, visit)\n \
               w := (u32 k) => walk(k, visit)\n w(n / 2)\n}\n\
               pub u0 each([]u32 xs, fn u0 (u32) f) {\n for x in xs { f(x) }\n}\n\
               u8 main() {\n mut s := 0u32\n walk(6, (k) => s += k)\n each(&[1u32], (x) => s += x)\n 0\n}";
    let (program, typed) = lift_ok(src);
    let names: Vec<String> = typed.bodies.keys().map(|d| item_path(&program, *d)).collect();
    for gone in ["walk", "walk::lambda#1"] {
        assert!(!names.iter().any(|n| n == gone), "`{gone}` is still compiled: {names:?}");
    }
    for kept in ["walk[main::lambda#1]", "each", "each[main::lambda#2]"] {
        assert!(names.iter().any(|n| n == kept), "`{kept}` is missing: {names:?}");
    }
}

/// A program whose closures each call `width` closures of the level below, `depth` levels deep, ending in closures
/// that write `x`; `tail` follows the closures in `main` (review probes c01–c05).
fn wide_closures(width: usize, depth: usize, tail: &str) -> String {
    let mut src = String::from("u0 take(fn u0 () f) { f() }\nu8 main() {\n mut x := 0u32\n");
    for i in 0..width {
        src += &format!(" c0_{i} := () => x +%= {}\n", i + 1);
    }
    for k in 1..=depth {
        for i in 0..width {
            let calls: Vec<String> = (0..width).map(|j| format!("c{}_{}()", k - 1, (i + j) % width)).collect();
            src += &format!(" c{k}_{i} := () => {{ {} }}\n", calls.join("; "));
        }
    }
    src + tail + "\n 0\n}"
}

/// A closure that would capture more than 256 values (those of the closures it uses included) is an error at the
/// closure, before its captures are collected, so that wide nesting fails fast instead of growing exponentially —
/// whether the closures are only bound, called or passed on (review probes c01–c05). Each too-large closure is
/// reported once; the closures that use it are not reported again.
#[test]
fn closures_with_too_many_captures_are_errors() {
    let msg = "more than the 256 a closure may take";
    for (width, depth, tail) in [(2, 24, ""), (2, 24, " c24_0()"), (4, 7, " take(c7_0)"), (4, 6, " c6_1()")] {
        let started = std::time::Instant::now();
        let (_, _, errors) = lift(&wide_closures(width, depth, tail));
        assert!(started.elapsed().as_secs() < 10, "specialization took {:?}", started.elapsed());
        assert_eq!(errors.len(), width, "{width}x{depth}: one error per too large closure: {errors:?}");
        assert!(errors.iter().all(|d| d.msg.contains(msg)), "{errors:?}");
    }
    let src = wide_closures(2, 9, "");
    let (_, _, errors) = lift(&src);
    let [d, _] = errors.as_slice() else { panic!("{errors:?}") };
    assert!(d.msg.starts_with("this closure would take 512 captured values"), "{}", d.msg);
    assert_eq!(labels(&src, d), vec![
        "22: the closure is written here",
        "22: it uses the closure `c8_0`, which takes 256 captured values",
        "22: it uses the closure `c8_1`, which takes 256 captured values",
    ]);
}

/// Closures up to 256 captured values compile: four levels of closures that each call four others, called directly
/// and passed on; the instance takes the 256 values after its (empty) parameter.
#[test]
fn wide_closures_within_the_bound_compile() {
    let (program, typed) = lift_ok(&wide_closures(4, 4, " c4_0()\n take(c4_1)"));
    let instance = |d: &&DefId| item_path(&program, **d).starts_with("take[");
    let take = typed.bodies.keys().find(instance).expect("an instance of `take`");
    assert_eq!(typed.fns[take].params.len(), 1 + 256);
}
