//! A task's own view (D243): the access checks through link parameters whose every call passes a link that no view
//! of other code covers, and the calls that definitely pass a link a running task holds a view on.

use super::*;

const ADAPT: &str = "u0 adapt(&mut usize x) { for i in 0 .. 20 { *x += i } }\n";

fn with_adapt(main: &str) -> Out {
    run(&format!("{ADAPT}u0 other(&mut usize y) {{ adapt(y) }}\nu0 peek(&usize y) {{ usize _k = *y }}\n\
                  u1 pick(usize v) {{ v % 2 == 0 }}\nu8 main() {{ {main}\n 0 }}"))
}

#[test]
fn a_task_accesses_its_own_link_without_checks() {
    for start in ["thread::spawn adapt(&mut n)", "thread::spawn { adapt(&mut n) }", "thread::pool(1).spawn adapt(&mut n)"] {
        let o = with_adapt(&format!("mut usize n = 300\n p := {start}\n p->join()"));
        assert!(o.all_proven("adapt", RtKind::AccessCheck), "{start}");
        assert!(o.errors().is_empty(), "{start}: {:?}", o.errors());
    }
}

#[test]
fn tasks_with_links_to_different_variables_need_no_checks() {
    let o = with_adapt("mut usize a = 1\n mut usize b = 2\n p := thread::spawn adapt(&mut a)\n \
                        q := thread::spawn adapt(&mut b)\n p->join()\n q->join()");
    assert!(o.all_proven("adapt", RtKind::AccessCheck));
}

#[test]
fn the_fact_follows_the_link_into_callees() {
    let o = with_adapt("mut usize n = 300\n p := thread::spawn other(&mut n)\n p->join()");
    assert!(o.all_proven("adapt", RtKind::AccessCheck));
}

/// A call with a link that may point to a variable another task reads keeps the checks of the callee (and of the
/// functions it passes the link to), also of a function that a task runs with its own link.
#[test]
fn a_call_with_a_link_under_another_view_keeps_the_checks() {
    let o = with_adapt("mut usize n = 300\n t := thread::spawn adapt(&mut n)\n t->join()\n mut usize m = 1\n \
                        mut usize o = 2\n mut &mut usize l = &mut o\n if pick(n) { l = &mut m }\n \
                        u := thread::spawn peek(&m)\n other(l)\n u->join()");
    assert!(o.errors().is_empty(), "the link may point elsewhere: {:?}", o.errors());
    assert!(o.reasons("adapt", RtKind::AccessCheck).contains(&ReasonKind::Parameter));
}

#[test]
fn a_call_that_definitely_passes_a_viewed_link_is_an_error() {
    let o = with_adapt("mut usize m = 1\n &mut usize l = &mut m\n u := thread::spawn peek(&m)\n other(l)\n u->join()");
    let expected = "the link `l` to `m` cannot be passed to `other` here: a running task reads `m`";
    assert!(o.errors().iter().any(|e| e.contains(expected)), "{:?}", o.errors());
    // reading through the link does not conflict with the shared view of the task
    let o = with_adapt("mut usize m = 1\n &usize l = &m\n u := thread::spawn peek(&m)\n peek(l)\n u->join()");
    assert!(o.errors().is_empty(), "{:?}", o.errors());
    // the direct form is refuted as an access already, and reported once
    let o = with_adapt("mut usize m = 1\n u := thread::spawn adapt(&mut m)\n other(&mut m)\n u->join()");
    assert_eq!(o.errors().len(), 1, "{:?}", o.errors());
}

/// A function called through a pointer that is not devirtualized has callers the compiler does not see.
#[test]
fn functions_called_through_pointers_keep_their_checks() {
    let adds: String = (1..=8).map(|k| format!("u0 add{k}(&mut usize x) {{ *x += {k} }}\n")).collect();
    let names: Vec<String> = (1..=8).map(|k| format!("add{k}")).collect();
    let o = run(&format!(
        "{ADAPT}{adds}u8 main() {{ mut usize n = 300\n p := thread::spawn adapt(&mut n)\n p->join()\n \
         fs := [adapt, {}]\n fn (&mut usize) f = fs[n % 9]\n f(&mut n)\n 0 }}",
        names.join(", ")
    ));
    assert!(!o.all_proven("adapt", RtKind::AccessCheck));
}

/// An access through a link stored in the target is not made through the parameter's target.
#[test]
fn accesses_through_stored_links_keep_their_checks() {
    let o = run("struct Cell(usize v)\nstruct Holder(*mut Cell c)\nu0 bump(&mut Holder h) { h.c.v += 1 }\n\
                 u8 main() { mut c := Cell(2)\n q := thread::spawn { &mut Cell l = &mut c\n l.v += 1 }\n \
                 mut h := Holder(new Cell(1))\n p := thread::spawn bump(&mut h)\n p->join()\n q->join()\n 0 }");
    assert!(o.errors().is_empty(), "{:?}", o.errors());
    // `h.c.v` lies in the heap object the owner `h.c` points to, a root of its own, which the view of the task
    // started before (and still running at the start of `bump`) may be held on as far as the types tell
    assert!(!o.all_proven("bump", RtKind::AccessCheck));
}

/// A task runs under the views held where it is started: a task joined before is no view there, whatever it
/// viewed.
#[test]
fn accesses_through_stored_links_under_no_view_at_the_start_are_proven() {
    let o = run("struct Cell(usize v)\nstruct Holder(*mut Cell c)\nu0 bump(&mut Holder h) { h.c.v += 1 }\n\
                 u8 main() { mut h := Holder(new Cell(1))\n p := thread::spawn bump(&mut h)\n p->join()\n \
                 mut c := Cell(2)\n q := thread::spawn { &mut Cell l = &mut c\n l.v += 1 }\n q->join()\n 0 }");
    assert!(o.errors().is_empty(), "{:?}", o.errors());
    assert!(o.all_proven("bump", RtKind::AccessCheck));
}

const PUT: &str = "struct W([char] s, i64 b)\n\
                   u0 put(&mut [char] out, &mut W v) { lock v.b as mut x { out.push('x')\n x += 1 } }\n";

/// The root of a parameter's target is one its arguments point into: a link to a local of type `[char]` cannot
/// point into the `W` the callee locks, although a `[char]` may lie in a `W`.
#[test]
fn a_parameter_whose_arguments_are_other_locals_is_not_under_the_view() {
    let o = run(&format!("{PUT}u8 main() {{ mut w := W(\"ab\".to_str(), 1)\n mut out := new [char]\n \
                          put(&mut out, &mut w)\n 0 }}"));
    assert!(o.all_proven("put", RtKind::AccessCheck));
}

/// One argument that may point into a `W` (a field of one, a link of unknown source, a function pointer's
/// unknown callers) keeps the check.
#[test]
fn a_parameter_that_may_point_into_the_viewed_type_keeps_the_check() {
    let field = "l := &mut w.s\n m := &mut w\n put(l, m)";
    let returned = "m := &mut w\n put(name(m), m)";
    let pointer = "f := put\n l := &mut w.s\n m := &mut w\n f(l, m)";
    for second in [field, returned, pointer] {
        let o = run(&format!(
            "{PUT}&mut [char] name(&mut W w) {{ &mut w.s }}\n\
             u8 main() {{ mut w := W(\"ab\".to_str(), 1)\n mut out := new [char]\n put(&mut out, &mut w)\n \
             {second}\n 0 }}"
        ));
        assert!(!o.all_proven("put", RtKind::AccessCheck), "{second}");
    }
}
