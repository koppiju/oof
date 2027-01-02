//! The lints (`lints.rs`): warnings about unused code, unreachable code and operations on constants that always
//! fail.

use crate::passes::resolver::load_source;
use crate::passes::type_checker::{check_program, collect_symbols, lint_program};
use crate::utils::diag::{Diag, Diags, Severity};

/// The diagnostics of the lints of the single-module program `src` (which must type-check).
#[track_caller]
fn lint(src: &str) -> Vec<Diag> {
    let mut diags = Diags::default();
    let program = load_source(src, &mut diags);
    let typed = check_program(&program, &mut diags);
    let errors: Vec<&String> = diags.errors().map(|d| &d.msg).collect();
    assert!(errors.is_empty(), "unexpected type errors: {errors:#?}\nin:\n{src}");
    lint_program(&program, &typed, &collect_symbols(&program, &typed), &Default::default())
}

/// The messages of the lints of `src`, warnings and errors.
#[track_caller]
fn messages(src: &str) -> Vec<String> {
    lint(src).iter().map(|d| format!("{}: {}", d.severity.name(), d.msg)).collect()
}

/// `stmts` in `u8 main() { .. 0 }`.
fn main(stmts: &str) -> String {
    format!("u8 main() {{\n{stmts}\n0\n}}\n")
}

/// The only diagnostic of the lints of `src`.
#[track_caller]
fn only(src: &str) -> Diag {
    let diags = lint(src);
    assert_eq!(diags.len(), 1, "expected one diagnostic, got {:#?}", diags.iter().map(|d| &d.msg).collect::<Vec<_>>());
    diags.into_iter().next().unwrap()
}

#[track_caller]
fn clean(src: &str) {
    assert_eq!(messages(src), Vec::<String>::new(), "in:\n{src}");
}

#[test]
fn unused_variables_are_reported_with_a_fix() {
    let src = main("x := 1\ny := 2\ndiscard y");
    let d = only(&src);
    assert_eq!((d.severity, d.msg.as_str()), (Severity::Warning, "the variable `x` is never used"));
    assert_eq!(d.labels_by_line(&src), vec!["2: `x` is declared here"]);
    assert!(d.fixed(&src).contains("_x := 1"));
    assert!(d.notes.iter().any(|n| n.contains("`@allow(unused_variable)`")));
    // a variable that is only assigned
    let src = main("mut u32 x = 1\nx = 2");
    let d = only(&src);
    assert_eq!(d.msg, "the variable `x` is assigned but never read");
    assert!(d.labels_by_line(&src).contains(&"3: `x` is assigned here, but the value is never read".to_string()));
}

#[test]
fn unused_bindings_of_loops_and_patterns() {
    let src = main("mut s := 0\nfor i in 0..3 { s += 1 }\ndiscard s");
    let d = only(&src);
    assert_eq!(d.msg, "the variable `i` is never used");
    assert!(d.fixed(&src).contains("for _ in 0..3"), "{}", d.fixed(&src));
    assert_eq!(messages(&main("?u32 o = some(1)\nif some(v) = o { }")), ["warning: the variable `v` is never used"]);
}

/// An unused variable of a pattern may be a misspelt constant, which the warning names.
#[test]
fn unused_bindings_that_resemble_constants() {
    let program = |arm: &str| format!("i64 NOT_FOUND = 2\nu8 main() {{ match NOT_FOUND {{ {arm} => 1 }} }}\n");
    let hint = "hint: a similar name exists: the constant `NOT_FOUND`".to_string();
    assert!(only(&program("NOT_FUOND")).notes.contains(&hint));
    assert!(!only(&program("code")).notes.iter().any(|n| n.contains("similar")));
}

#[test]
fn unused_variables_that_are_silenced() {
    // `_`, parameters, used variables, `@allow`
    clean(&main("_x := 1"));
    clean("u32 f(u32 a) { 1 }\nu8 main() { discard f(1); 0 }");
    clean(&main("x := 1\ndiscard x"));
    clean("@allow(unused_variable)\nu8 main() {\nx := 1\n0\n}");
    clean("@!allow(unused_variable)\nu8 main() {\nx := 1\n0\n}");
}

#[test]
fn mut_that_is_never_needed() {
    let src = main("mut x := 1\ndiscard x");
    let d = only(&src);
    assert_eq!(d.msg, "`x` is declared `mut` but never changed");
    assert_eq!(d.fixed(&src), main("x := 1\ndiscard x"));
    // an owner's target changes without `mut` on the variable
    let point = "struct P(i32 x)\n";
    let src = format!("{point}{}", main("mut p := new P(1)\np.x = 2\ndiscard p"));
    assert_eq!(messages(&src), ["warning: `p` is declared `mut` but never changed"]);
    // `&mut [T] v` in a type is no declaration modifier
    let src = "u0 f(&mut [u8] v) { v.push(1) }\nu8 main() {\nmut [u8] w = new [u8]\nf(&mut w)\n0\n}";
    clean(src);
}

#[test]
fn changes_that_need_mut() {
    let point = "pub struct P(i32 x)\nimpl P { pub u0 mut.set(i32 v) { this.x = v } }\n";
    for stmts in [
        "mut x := 1\nx += 1\ndiscard x",
        "mut p := P(1)\np.x = 2\ndiscard p",
        "mut p := P(1)\np.set(3)\ndiscard p",
        "mut p := P(1)\nr := &mut p\nr.x = 1",
        "mut [u8] v = new [u8]\nv.push(1)\ndiscard v",
        "mut [i32; 2] a = [1, 2]\nfor x in &mut a { *x = 0 }\ndiscard a",
        "mut [i32; 2] a = [1, 2]\na[0] = 3\ndiscard a",
        "mut [i32; 2] a = [1, 2]\n[]mut i32 s = a[..]\ns[0] = 1",
        "mut p := new P(1)\np = new P(2)\ndiscard p",
    ] {
        clean(&format!("{point}{}", main(stmts)));
    }
    // a binding that links to the matched value: `mut` makes the link mutable
    clean(
        "struct C(?i64 c)\nu0 bump(&mut C k) { if some(mut c) = &mut k.c { c += 1 } }\nu8 main() { mut k := C(none)\nbump(&mut k)\n0 }",
    );
}

/// D173: a `mut` binding that holds a value taken out of a place and is only changed gets the warning that the
/// changes are lost, and no other warning about the same variable.
#[test]
fn lost_changes_of_values_taken_out_of_places() {
    let table = "@affine struct Slot(u32 count)\npub struct Table(?Slot slot)\nimpl Table {\n";
    let src = |body: &str| format!("{table}    pub u0 mut.bump() {{ {body} }}\n}}\nu8 main() {{ 0 }}");
    let d = only(&src("if some(mut e) = this.slot { e.count += 1 }"));
    assert_eq!(d.msg, "the changes to `e` are lost");
    assert!(d.hints().contains(&"match a mutable link to change the value in place: `&mut this.slot`"));
    // assigned as a whole: not also unused or assigned but never read
    assert_eq!(messages(&src("if some(mut e) = this.slot { e = Slot(2) }")), ["warning: the changes to `e` are lost"]);
    clean(&src("if some(e) = &mut this.slot { e.count += 1 }"));
    // the changed value is used, or the matched value was a temporary: nothing is lost
    clean(&src("if some(mut e) = this.slot { e.count += 1\n this.slot = some(e) }"));
    clean(&src("if some(mut e) = some(Slot(1)) { e.count += 1\ndiscard e }"));
    // the same for a copied value
    let copied = |body: &str| src(body).replace("@affine ", "");
    let d = only(&copied("if some(mut e) = this.slot { e.count += 1 }"));
    assert_eq!(d.msg, "the changes to `e` are lost");
    assert!(d.hints()[0].starts_with("match a mutable link and bind `mut e` to change the value in place: `&mut this.slot`"));
    clean(&copied("if some(mut e) = &mut this.slot { e.count += 1 }"));
    clean(&copied("if some(mut e) = this.slot { e.count += 1\n this.slot = some(e) }"));
}

/// A copy of a value in a place that is only changed gets the warning, too; one that is used does not.
#[test]
fn lost_changes_of_copies() {
    let src = |body: &str| {
        format!(
            "pub struct Item(u32 n, [u8; 2] b)\nimpl Item {{ pub u0 mut.inc() {{ this.n += 1 }}\n    \
             pub u32 mut.count_up() {{ this.n += 1; this.n }}\n    pub u0 mut.log([]mut u8 to) {{ to[0] = this.n as u8 }} }}\n\
             pub u0 f(&mut [Item] xs, &mut Item link, []mut u8 bytes) {{ {body} }}\nu8 main() {{ 0 }}"
        )
    };
    let lost = |body: &str, hint: &str| {
        let d = only(&src(body));
        assert!(d.msg.starts_with("the changes to `x` are lost"), "{body}: {}", d.msg);
        assert_eq!(d.hints(), [hint], "{body}");
    };
    lost("mut x := xs[0]\nx.n += 1", "link to the place to change its value: `x := &mut xs[0]`");
    lost("mut x := xs[0]\nx.b[1] = 1", "link to the place to change its value: `x := &mut xs[0]`");
    lost("mut x := *link\nx.n = 2", "link to the place to change its value: `x := &mut *link`");
    lost("mut x := xs[0]\nx.inc()", "link to the place to change its value: `x := &mut xs[0]`");
    let in_loop = "loop over links to change the elements in place: `for x in &mut xs`";
    lost("for mut x in xs { x.n += 5 }", in_loop);
    lost("for mut x in xs { x.inc() }", in_loop);
    // the place cannot be changed as it is
    let remove = |place: &str| format!("remove the change: `{place}` is read-only here, so it cannot be changed in place either");
    lost("ys := [xs[0]]\nfor mut x in ys { x.n += 5 }", "declare `ys` `mut` and loop over links to change the elements in place: `for x in &mut ys`");
    lost("ys := [xs[0]]\nmut x := ys[0]\nx.n += 5", "declare `ys` `mut` and link to the place to change its value: `x := &mut ys[0]`");
    lost("l := &xs[0]\nmut x := *l\nx.n += 5", &remove("*l"));
    // a type that is declared `@copy` says that changing a copy with its functions is wanted
    let declared = messages(&src("mut x := xs[0]\nx.inc()").replace("pub struct Item", "@copy pub struct Item"));
    assert!(!declared.iter().any(|m| m.contains("lost")), "{declared:?}");
    for used in [
        "mut x := xs[0]\nx.n += 1\nxs[1] = x",
        "mut x := xs[0]\nx.n += 1\n_y := x.n",
        "mut x := xs[0]\n_n := x.count_up()",
        "mut x := xs[0]\nx.log(bytes)",
        "for mut x in xs { x.n += 5\n_y := x }",
        "for x in &mut xs { x.n += 5 }",
        "x := &mut xs[0]\nx.n += 1",
        // the elements of a slice are no part of the variable
        "mut x := bytes\nx[0] = 1",
        "mut x := Item(1, [0; 2])\nx.n += 1\ndiscard x",
    ] {
        let found = messages(&src(used));
        assert!(!found.iter().any(|m| m.contains("lost")), "{used}: {found:?}");
    }
    clean(&src("mut _x := xs[0]\n_x.n += 1"));
}

/// A slice that a pattern copies out of a place: changing its elements changes the original.
#[test]
fn elements_of_a_copied_slice_are_not_lost() {
    clean("pub struct S(?[]mut u8 s)\npub u0 f(S v) { if some(mut e) = v.s { e = e[1..]\ne[0] = 1 } }\nu8 main() { 0 }");
}

/// `while some(j) = q.pending` with a payload that is copied: the place keeps it, so the condition never changes.
#[test]
fn loops_over_a_copied_payload() {
    let decls = "pub struct Job(u32 id)\npub struct Queue(?Job pending, ?Job next, [?Job] all, u32 done)\n\
                 pub u0 other(&mut Queue q) { q.pending = none }\npub u0 look(&Queue q) { _q := q }\n\
                 pub u0 number(&mut u32 n) { *n = 1 }\n";
    let main = |body: &str| format!("{decls}pub u0 f(mut Queue q) {{ {body} }}\nu8 main() {{ 0 }}");
    let method = |body: &str| {
        format!(
            "{decls}impl Queue {{\n    pub u0 mut.next() {{ this.pending = none }}\n    pub u32 .count() {{ this.done }}\n\
             \x20   pub u0 mut.f() {{ {body} }}\n}}\nu8 main() {{ 0 }}"
        )
    };
    let endless = |src: &str, place: &str| {
        let d = only(src);
        assert_eq!(d.msg, format!("this loop gets the same value from `{place}` in every iteration"), "{src}");
        assert!(d.hints().contains(&format!("take the value explicitly: `= replace(&mut {place}, none)`").as_str()), "{src}");
        assert!(d.hints().contains(&"declare `Job` `@affine` if its values must not be copied"), "{src}");
    };
    endless(&main("while some(j) = q.pending { q.done += j.id }"), "q.pending");
    endless(&main("while some(j) = q.pending { q.next = some(j) }"), "q.pending");
    endless(&main("while some(j) = q.pending { look(&q)\nq.done = j.id }"), "q.pending");
    endless(&main("mut n := 0u32\nwhile some(j) = q.pending { number(&mut n)\nq.done = n + j.id }"), "q.pending");
    endless(&main("i := 1usize\nwhile some(j) = q.all[i] { q.done += j.id }"), "q.all[i]");
    endless(&method("while some(j) = this.pending { this.done += j.id + this.count() }"), "this.pending");
    for changed in [
        "while some(j) = q.pending { q.pending = q.next\nq.done += j.id }",
        "while some(j) = q.pending { q = Queue(none, some(j), [], 0) }",
        "while some(j) = q.pending { q.done += j.id\nother(&mut q) }",
        "while some(j) = replace(&mut q.pending, none) { q.done += j.id }",
        "mut i := 0usize\nwhile some(j) = q.all[i] { q.done += j.id\ni += 1 }",
        "l := &mut q\nwhile some(j) = l.pending { l.done += j.id\nq.pending = none }",
        "l := &mut q\nwhile some(j) = q.pending { l.pending = none\nl.done += j.id }",
        "l := &mut q\nwhile some(j) = q.pending { other(l)\n_j := j }",
        "g := () => { q.pending = none }\nwhile some(j) = q.pending { g()\n_j := j }",
        "while some(j) = q.all.pop() { _j := j\nq.done += 1 }",
    ] {
        let found = messages(&main(changed));
        assert!(!found.iter().any(|m| m.contains("same value")), "{changed}: {found:?}");
    }
    clean(&method("while some(j) = this.pending { this.done += j.id; this.next() }"));
    // the loop ends by itself
    clean(&main("while some(j) = q.pending { q.done += j.id\nif q.done > 9 { break } }"));
    clean(&method("while some(j) = this.pending { this.done += j.id\nif j.id > 9 { return } }"));
    endless(&method("while some(j) = this.pending { for _ in 0..j.id { break } }"), "this.pending");
    // a place that cannot be emptied as it is
    let hint = |params: &str, place: &str| {
        let d = only(&format!("{decls}pub u32 f({params}) {{\nmut n := 0u32\nwhile some(j) = {place} {{ n += j.id }}\nn }}\nu8 main() {{ 0 }}"));
        d.hints()[1].to_string()
    };
    let link = hint("&Queue q", "q.pending");
    assert_eq!(link, "use `if` to run the body once: `q.pending` is read-only here, so the loop cannot empty it");
    assert_eq!(hint("Queue r", "r.pending"), "declare `r` `mut` and take the value explicitly: `= replace(&mut r.pending, none)`");
    // the value of a move type is taken
    clean(&main("while some(j) = q.pending { q.done += j.id }").replace("pub struct Job", "@affine pub struct Job"));
    let allowed = main("while some(j) = q.pending { q.done += j.id }").replace("pub u0 f(", "@allow(unchanged_condition)\npub u0 f(");
    clean(&allowed);
}

/// Taking a value out of an optional leaves `none` only if the value is moved. With an inferred copy type it stays, which is
/// reported where the code shows that it should not.
#[test]
fn optionals_that_keep_a_taken_value() {
    let src = |f: &str| {
        format!(
            "pub struct Job(u32 id)\npub struct Queue(?Job next, [?Job] all, u32 done)\npub u0 run(Job j) {{ _j := j }}\n\
             pub u0 look(&Job j) {{ _j := j }}\nimpl Queue {{\n    pub u0 mut.count() {{ this.done += 1 }}\n    \
             pub u0 mut.count_twice() {{ this.count(); this.count() }}\n    \
             pub u0 mut.clear() {{ this.next = none }}\n    pub u0 mut.clear_all() {{ this.count(); this.clear() }}\n    {f}\n}}\n\
             u8 main() {{ 0 }}"
        )
    };
    let stays = |f: &str, place: &str, take: &str| {
        let d = only(&src(f));
        assert_eq!(d.msg, format!("`{place}` keeps the value that is taken here"), "{f}");
        assert!(d.hints().contains(&format!("write `{take}` to take the value out").as_str()), "{f}: {:?}", d.hints());
        assert!(d.hints().contains(&"declare `Job` `@copy` if the copy is wanted, or `@affine` to move its values"), "{f}");
        // both declarations end the warning, and so does the first hint
        for decl in ["@copy pub struct Job", "@affine pub struct Job"] {
            clean(&src(f).replace("pub struct Job", decl));
        }
        clean(&src(&f.replacen(take.trim_start_matches("replace(").trim_start_matches("&mut ").split(", none)").next().unwrap(), "\u{1}", 1).replace(
            if take.ends_with("?!") { "\u{1}?!" } else { "\u{1}" },
            take,
        )));
    };
    let next = "replace(&mut this.next, none)";
    stays("pub ?Job mut.take() { this.next }", "this.next", next);
    stays("pub ?Job mut.take() { return this.next }", "this.next", next);
    stays("pub ?Job mut.take(u1 c) { if c { this.next } else { none } }", "this.next", next);
    stays("pub ?Job mut.take() { t := this.next\nthis.done += 1\nt }", "this.next", next);
    stays("pub Job mut.take() { this.next?! }", "this.next", "replace(&mut this.next, none)?!");
    stays("pub Job mut.pop() { j := this.next else { return Job(0) }\nj }", "this.next", next);
    stays("pub ?Job mut.take_next() { this.count_twice()\nthis.next }", "this.next", next);
    stays("pub Job mut.try_pop() { match this.next { some(j) => j, none => Job(0) } }", "this.next", next);
    // a mutable link that serves only to take the value
    let link = "replace(&mut *s, none)";
    stays("pub ?Job mut.last() { s := &mut this.next\n*s }", "*s", link);
    stays("pub u0 mut.tick() { for s in &mut this.all { if some(j) = *s { run(j) } } }", "*s", link);
    // (the link itself is what `replace` needs)
    let each = "pub u0 mut.tick() { for &mut slot in this.all { if some(j) = slot { run(j) } } }";
    let d = only(&src(each));
    let hints = ["write `replace(slot, none)` to take the value out", "write `&*slot` to only look at the value"];
    assert_eq!((d.msg.as_str(), &d.hints()[..2]), ("`slot` keeps the value that is taken here", &hints[..]));
    clean(&src(&each.replace("= slot", "= replace(slot, none)")));
    clean(&src(&each.replace("= slot", "= &*slot")));
    stays("pub u0 tick(&mut ?Job s) { if some(j) = *s { run(j) } }", "*s", link);
    for f in [
        // only looked at
        "pub ?Job .peek() { this.next }",
        "pub u0 mut.tick() { if some(j) = this.next { this.done += j.id } }",
        "pub u0 mut.tick() { if some(j) = this.next { look(&j) } }",
        "pub u0 mut.tick() { if some(j) = &this.next { run(j) } }",
        "pub u0 mut.tick() { if this.next != none { this.done += 1 } }",
        "pub u0 mut.tick() { t := this.next\nif some(j) = t { this.done += j.id } }",
        // used again, which is no reason to warn
        "pub ?Job mut.newest() { this.next }",
        "pub Job mut.must() { this.next?! }",
        "pub u0 mut.tick() { if some(j) = this.next { run(j) } }",
        "pub u0 mut.tick() { if some(j) = this.next { run(j)\nthis.count_twice() } }",
        "pub u0 mut.tick() { for i in 0..this.all.len { if some(j) = this.all[i] { run(j) } } }",
        "pub u0 tick(mut Queue q) { q.count()\nif some(j) = q.next { run(j) }\nif some(j) = &q.next { look(&j) } }",
        // the result is another value
        "pub u32 mut.take_all() { if some(j) = this.next { run(j) }\nthis.done }",
        // the link has another use, or the place is written
        "pub u0 mut.tick() { for s in &mut this.all { if some(j) = *s { run(j)\n*s = none } } }",
        "pub ?Job mut.last() { s := &mut this.next\nt := *s\nthis.next = none\nt }",
        "pub ?Job mut.last() { s := &mut *this\ns.done += 1\ns.next }",
        "pub u0 mut.tick() { for s in &this.all { if some(j) = *s { run(j) } } }",
        // written in the function
        "pub ?Job mut.take() { j := this.next\nthis.next = none\nj }",
        "pub ?Job mut.take() { j := this.next\nthis.clear()\nj }",
        "pub ?Job mut.take() { j := this.next\nthis.clear_all()\nj }",
        "pub ?Job mut.take() { j := this.next\n*this = Queue(none, [], 0)\nj }",
        "pub ?Job mut.take() { s := &mut *this\nj := this.next\ns.next = none\nj }",
        // nobody sees the variable again
        "pub ?Job take_last(mut Queue q) { q.count()\nq.next }",
    ] {
        clean(&src(f));
    }
    clean(&src("@allow(inferred_copy)\n    pub ?Job mut.take() { this.next }"));
    // the colors of an enum without payloads are values like numbers
    clean("pub enum Color(Red, Green)\npub struct Pen(?Color c)\nimpl Pen { pub ?Color mut.take() { this.c } }\nu8 main() { 0 }");
}

/// `for x in it` over an iterator that is copied runs over a copy.
#[test]
fn iterators_that_are_used_after_a_loop() {
    let src = |body: &str| {
        format!(
            "pub struct Count(u32 i, u32 n)\nimpl Iterator[u32] for Count {{\n    ?u32 mut.next() {{\n        \
             if this.i == this.n {{ return none }}\n        this.i += 1\n        some(this.i)\n    }}\n}}\n\
             pub u0 f() {{ {body} }}\nu8 main() {{ 0 }}"
        )
    };
    let copied = |body: &str, hint: &str| {
        let found = lint(&src(body));
        let d = found.iter().find(|d| d.msg == "this loop does not advance `c`");
        let d = d.unwrap_or_else(|| panic!("{body}: {:?}", messages(&src(body))));
        assert!(d.hints().contains(&hint), "{body}: {:?}", d.hints());
        assert!(messages(&src(body).replace("pub struct Count", "@copy pub struct Count")).iter().all(|m| !m.contains("advance")));
    };
    let in_place = "iterate over it in place to advance it: `in &mut c`";
    copied("mut c := Count(0, 5)\ndiscard c.next()\nfor x in c { if x == 3 { break } }\nfor _ in c {}", in_place);
    copied("c := Count(0, 5)\nfor _ in c { break }\nfor _ in c {}", &format!("declare `c` `mut` and {in_place}"));
    copied("c := Count(0, 5)\nfor _ in 0..3u8 { for _ in c { break } }", &format!("declare `c` `mut` and {in_place}"));
    for body in [
        "for _ in Count(0, 5) {}",
        "c := Count(0, 5)\nfor _ in c { break }",
        // the whole range again
        "c := Count(0, 5)\nfor _ in c {}\nfor _ in c {}",
        "c := Count(0, 5)\nfor _ in c { for _ in c {} }",
        "c := Count(0, 5)\nfor _ in c { for _ in 0..3u8 { break } }\nfor _ in c {}",
        "mut c := Count(0, 5)\nfor _ in &mut c { break }\nfor _ in c {}",
        "for i in 0..3u32 { c := Count(i, 5)\nfor _ in c {} }",
        "mut c := Count(0, 5)\nfor _ in c { break }\nc = Count(1, 5)",
    ] {
        assert!(messages(&src(body)).iter().all(|m| !m.contains("advance")), "{body}");
    }
}

/// `free(Self self)` of a type that is copied: the caller keeps its value.
#[test]
fn copied_types_with_functions_that_end_their_values() {
    let src = |f: &str| format!("pub struct Buf(usize addr)\nimpl Buf {{ {f} }}\nu8 main() {{ 0 }}");
    let d = only(&src("pub u0 free(Self self) { _a := self.addr }"));
    assert_eq!(d.msg, "values of `Buf` can still be used after `free`");
    assert_eq!(d.hints(), ["declare `Buf` `@affine` if `free` ends the value, or `@copy` if copies are wanted"]);
    for decl in ["@copy pub struct Buf", "@affine pub struct Buf", "@allow(inferred_copy)\npub struct Buf"] {
        clean(&src("pub u0 free(Self self) { _a := self.addr }").replace("pub struct Buf", decl));
    }
    // by what it does, whatever its name is, where it is declared and how the resource is named
    let handle = "extern \"C\" { i32 fclose(usize f); }\n";
    let heap = "use sal.heap\n";
    let dealloc = "unsafe heap::dealloc(b.addr as #mut u32 as #own u32)";
    for (uses, f) in [
        (heap, format!("pub u0 done(Self b) {{ {dealloc} }}")),
        (heap, "pub u0 done(Self b) { p := b.addr as #mut u32\nunsafe heap::dealloc(p as #own u32) }".into()),
        (heap, format!("pub u32 done(u32 x, Self b) {{ {dealloc}\nx }}")),
        (heap, format!("pub u0 done(Self b) {{ end(b) }}\n}}\nu0 end(Buf b) {{ {dealloc} }}\nimpl Buf {{")),
        (handle, "pub i32 done(Self self) { unsafe fclose(self.addr) }".into()),
    ] {
        let found = messages(&format!("{uses}{}", src(&f)));
        assert_eq!(found, ["warning: values of `Buf` can still be used after `done`"], "{f}");
    }
    let generic = "pub struct Id[T](usize n)\nimpl Id[T] { pub u0 close(Self self) { _n := self.n } }\nu8 main() { 0 }";
    assert_eq!(messages(generic), ["warning: values of `Id` can still be used after `close`"]);
    let free = "pub struct Buf(usize addr)\npub u0 free(Buf b) { _a := b.addr }\nu8 main() { 0 }";
    assert_eq!(messages(free), ["warning: values of `Buf` can still be used after `free`"]);
    // the value can be used again, but nothing is lost
    for f in [
        "pub Self moved(Self self) { Buf(self.addr + 1) }",
        "pub u0 .show() { _a := this.addr }",
        "pub usize len2(Self self) { self.addr * self.addr }",
        "pub usize close(Self self, Self to) { self.addr - to.addr }",
        "pub u0 log(Self self) { _a := self.addr }",
        "pub ?Self release(Self self) { some(self) }",
        "pub u32 load(Self self) { unsafe *(self.addr as #u32) }",
    ] {
        clean(&src(f));
    }
}

/// Arguments out of order are held by variables of the compiler, which must not hide the names in them.
#[test]
fn named_arguments_use_the_names_in_them() {
    let pair = "u32 STEP = 100\nstruct Pair(u32 id = 1, u32 size)\nu8 main() { p := ";
    clean(&format!("{pair}Pair(size: STEP, id: 1)\n(p.id + p.size) as u8 }}"));
    clean(&format!("{pair}Pair(size: STEP)\n(p.id + p.size) as u8 }}"));
}

/// The names in a default value count as used, and its code is checked like that of a function, once.
#[test]
fn default_values_are_checked_where_they_are_declared() {
    clean("u32 STEP = 3\nu32 next() { STEP }\nu32 f(u32 x = next()) { x }\nu8 main() { (f() + f()) as u8 }");
    let unused = "u32 f(u32 x = { y := 1u32\n 2 }) { x }\nu8 main() { (f() + f()) as u8 }";
    assert_eq!(messages(unused), ["warning: the variable `y` is never used"]);
    let allowed = "@allow(unused_variable)\nu32 f(u32 x = { y := 1u32\n 2 }) { x }\nu8 main() { f() as u8 }";
    clean(allowed);
}

/// An item is used if only a condition names it.
#[test]
fn items_used_in_conditions() {
    clean("u32 LIMIT = 9\n@copy struct P(u32 n: n < LIMIT)\nu8 main() { P(1).n as u8 }");
    clean("@pure u1 small(u32 n) { n < 9 }\nu32 f(u32 n: n < 5) ensure small(f) { n }\nu8 main() { f(1) as u8 }");
}

#[test]
fn unused_private_items() {
    let src = "u32 helper(u32 x) { if x > 0 { helper(x - 1) } else { 0 } }\nstruct S(u32 a)\nimpl S { pub u32 .get() { this.a } }\nenum E(A, B)\nu32 G = 3\nu8 main() { 0 }\n";
    assert_eq!(
        messages(src),
        [
            "warning: the function `helper` is never used",
            "warning: the struct `S` is never used",
            "warning: the enum `E` is never used",
            "warning: the global variable `G` is never used",
        ]
    );
    let d = lint(src).remove(0);
    assert_eq!(d.fixed(src).lines().next(), Some("struct S(u32 a)"));
    // public, `_`, used, `@allow`
    clean("pub u32 helper() { 1 }\nu32 _later() { 2 }\nstruct S(u32 a)\nu8 main() { s := S(1)\ndiscard s.a\n0 }");
    clean("@allow(unused_item)\nu32 helper() { 1 }\nu8 main() { 0 }");
}

/// The names in a template are looked up in the module of the generator (D239): imports and private items that only a
/// template names are used.
#[test]
fn names_in_templates_are_used_in_the_module_of_a_generator() {
    let module = |attrs: &str, uses: &str, template: &str| {
        format!(
            "use std.meta::{{Code, Struct}}\n{uses}\ntrait Show {{ u32 show(); }}\n{attrs}\
             Code derive(&Struct s) {{ code {{ impl Show for $(s.ty.copy()) {{ u32 show() {{ {template} }} }} }} }}\n\
             u8 main() {{ 0 }}"
        )
    };
    let generator = "@implements(Show) ";
    let uses = "use std.time::{now, Instant}\nuse std.io\nu32 helper() { 1 }";
    clean(&module(generator, uses, "discard now(); Instant x = now(); io::println(f\"{helper()}\"); 1"));
    // the module that a hole names, and what no template names, is unused
    assert_eq!(
        messages(&module(generator, &format!("use std.meta\n{uses}"), "$(meta::int(1))")),
        [
            "warning: the function `helper` is never used",
            "warning: none of the imports `now`, `Instant` is used",
            "warning: the module `std.io` is imported as `io` but `io` is never used",
        ]
    );
    // a trait and a module with methods, used without their names
    clean(&module(generator, "use std.str", "\"a b\".split(' ').len as u32"));
    // without a generator the template only helps one of another module, which looks the names up
    let d = lint(&module("pub ", "use std.time::{now, Instant}", "discard now(); Instant::now(); 1"));
    assert_eq!(d.len(), 1, "{d:#?}");
    assert!(d[0].notes.iter().any(|n| n.starts_with("a template of this module names `now`")), "{:?}", d[0].notes);
}

#[test]
fn unused_imports() {
    let src = "use std.io\nu8 main() { 0 }\n";
    let d = only(src);
    assert_eq!(d.msg, "the module `std.io` is imported as `io` but `io` is never used");
    assert_eq!(d.fixed(src), "u8 main() { 0 }\n");
    let src = "use std.time::{now, Instant}\nu8 main() { discard now(); 0 }\n";
    let d = only(src);
    assert_eq!(d.msg, "the import `Instant` is never used");
    assert_eq!(d.fixed(src), "use std.time::{now}\nu8 main() { discard now(); 0 }\n");
    assert_eq!(
        messages("use std.time::{now, Instant}\nu8 main() { 0 }\n"),
        ["warning: none of the imports `now`, `Instant` is used"]
    );
    assert_eq!(
        messages("use std.time::*\nu8 main() { 0 }\n"),
        ["warning: nothing that `use std.time::*` imports is used"]
    );
    clean("use std.time::*\nu8 main() { discard now(); 0 }\n");
    clean("use std.io\nu8 main() { io::println(\"hi\"); 0 }\n");
    clean("pub use std.time::{now}\nu8 main() { 0 }\n");
    clean("@!allow(unused_import)\nuse std.io\nu8 main() { 0 }\n");
}

#[test]
fn unreachable_code() {
    let src = "u8 main() {\n    return 0\n    x := 1\n    discard x\n    0\n}\n";
    let d = only(src);
    assert_eq!(d.msg, "this code is never executed");
    assert_eq!(d.labels_by_line(src), vec!["2: this never completes, so nothing after it in the block runs"]);
    assert_eq!(d.fixed(src), "u8 main() {\n    return 0\n    \n}\n");
    let after_break = main("mut n := 0\nloop {\nbreak\nn += 1\n}\ndiscard n");
    assert_eq!(messages(&after_break), ["warning: this code is never executed"]);
    let after_panic = main("oof::STOP!!\nx := 1");
    assert_eq!(messages(&after_panic).len(), 2, "unreachable and unused: {:?}", messages(&after_panic));
    assert_eq!(messages(&main("unreachable(\"no\")\nreturn 1")), ["warning: this code is never executed"]);
    let src = "never stop() { oof::STOP!! }\nu8 main() {\nstop()\nreturn 1\n}\n";
    assert_eq!(messages(src), ["warning: this code is never executed"]);
    // a branch that returns does not end the block
    clean(&main("u32 x = 1\nif x > 0 { return 1 }\ndiscard x"));
    clean("@allow(unreachable_code)\nu8 main() {\nreturn 0\nreturn 1\n}\n");
}

#[test]
fn operations_on_constants_that_always_fail() {
    let d = only(&main("discard (1u8 << 9)"));
    assert_eq!((d.severity, d.msg.as_str()), (Severity::Error, "shift by 9 is out of range for `u8`"));
    let src = main("discard (200u8 + 100)");
    let d = only(&src);
    assert_eq!(d.msg, "this arithmetic always overflows: the result 300 does not fit `u8`");
    assert!(d.notes[0].contains("`200 + 100` is 300, but `u8` holds 0 to 255"), "{:?}", d.notes);
    for (stmts, msg) in [
        // the shifted value or the dividend need not be constant
        ("u32 a = 5\ndiscard (a << 32)", "shift by 32 is out of range for `u32`"),
        ("u32 a = 5\ndiscard (a / 0)", "division by zero: the divisor is always 0"),
        ("u32 a = 5\ndiscard (a % (2 - 2))", "remainder by zero: the divisor is always 0"),
        ("mut u8 a = 5\na <<= 8\ndiscard a", "shift by 8 is out of range for `u8`"),
        (
            "discard (1000000 * 1000000)",
            "this arithmetic always overflows: the result 1000000000000 does not fit `i32`",
        ),
        ("discard ((0u8 - 1) as u32)", "the result -1 does not fit `u8`"),
    ] {
        let found = messages(&main(stmts));
        assert!(found.iter().any(|m| m.contains(msg)), "{stmts}: {found:?}");
    }
    let src = "u8 LIMIT = 250\nu8 main() { discard (LIMIT + 10); 0 }\n";
    assert_eq!(messages(src), ["error: this arithmetic always overflows: the result 260 does not fit `u8`"]);
    // in range, wrapping, saturating, truncated by `as`
    clean(&main(
        "discard (1u8 << 7)\ndiscard (255u8 +% 1)\ndiscard (250u8 +| 10)\ndiscard (300 as u8)\ndiscard (100u8 + 155)",
    ));
}

#[test]
fn allow_names_existing_warnings() {
    let src = "@allow(unused_varible)\nu8 main() { 0 }\n";
    let d = only(src);
    assert_eq!(d.msg, "`@allow` names a warning that does not exist");
    assert!(d.hints().contains(&"did you mean `unused_variable`?"), "{:?}", d.notes);
}

/// Method calls find the methods of a trait only if it is in scope: they use its import.
#[test]
fn trait_imports_are_used_by_method_calls() {
    let module = "pub trait Shout { u32 .shout() }\nimpl Shout for u32 { u32 .shout() { *this * 2 } }\n";
    let src = "use .loud::{Shout}\nu8 main() { x := 2u32\nreturn x.shout() as u8 }\n";
    let mut diags = Diags::default();
    let mut sources = crate::passes::resolver::Overlay::default();
    let root = std::path::PathBuf::from("/virtual/main.oof");
    sources.set(root.clone(), src.to_string());
    sources.set(std::path::PathBuf::from("/virtual/loud.oof"), module.to_string());
    let program = crate::passes::resolver::load_program_from(&root, &sources, &mut diags);
    let typed = check_program(&program, &mut diags);
    assert!(!diags.has_errors(), "{:#?}", diags.list);
    let lints = lint_program(&program, &typed, &collect_symbols(&program, &typed), &Default::default());
    assert!(lints.is_empty(), "{:#?}", lints.iter().map(|d| &d.msg).collect::<Vec<_>>());
}
