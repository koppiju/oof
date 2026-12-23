//! Links in local values (carriers): structs, enums and arrays of links, and heap storage with links that a local
//! owns, are followed like link variables.

use super::*;

/// A boxed object to link into, values that hold links, and a global to lose links in.
const TYPES: &str = "@copy struct N(i32 v)\nstruct Box(*mut N p)\n@copy struct Pair(&N a, i32 n)\n\
                     @copy enum Pick(One(&N), Nothing)\nstruct Shelf([&N] items, ?&N best)\n\
                     @tls\nmut ?&N G = none\n";

/// `main` with a box `x` whose object is replaced after `body`.
fn main_with(body: &str) -> String {
    format!("{TYPES}u8 main() {{ mut x := Box(new N(1))\n {body}\n x.p = new N(2)\n 0 }}")
}

fn reasons_of(body: &str) -> Vec<ReasonKind> {
    run(&main_with(body)).reasons("main", RtKind::LifetimeCheck)
}

#[test]
fn links_in_local_values_end_with_the_values() {
    for value in
        ["c := Pair(&*x.p, 0)\n i32 v = c.a.v", "e := Pick::One(&*x.p)", "a := [&*x.p, &*x.p]\n i32 v = a[0].v"]
    {
        let o = run(&main_with(&format!("{{ {value} }}")));
        assert!(o.all_proven("main", RtKind::LifetimeCheck), "{value}");
        assert!(o.all_proven("main", RtKind::LinkCount), "{value}");
    }
}

/// A local value of links ends at its last use (D124), like a link variable: unused, it holds no link at the check;
/// used afterwards, the destruction of what it links to is an error.
#[test]
fn a_local_value_that_holds_a_link_ends_at_its_last_use() {
    for unused in ["c := Pair(&*x.p, 0)", "mut d := Pair(&*x.p, 0)\n { c := Pair(&*x.p, 0)\n d = c }"] {
        let o = run(&main_with(unused));
        assert!(o.hbc.diags.is_empty() && o.all_proven("main", RtKind::LifetimeCheck), "{unused}");
    }
    let used_later =
        format!("{TYPES}u8 main() {{ mut x := Box(new N(1))\n c := Pair(&*x.p, 0)\n x.p = new N(2)\n c.a.v as u8 }}");
    let o = run(&used_later);
    let errors: Vec<&str> = o.hbc.diags.iter().map(|d| d.msg.as_str()).collect();
    let expected = "overwriting `x.p` destroys the `N` it holds, but `c` may still link into it and is used afterwards";
    assert_eq!(errors, [expected]);
    assert_eq!(o.reasons("main", RtKind::LifetimeCheck), vec![ReasonKind::PathJoin]);
}

#[test]
fn links_in_owned_heap_storage_end_with_the_owner() {
    let o = run(&main_with("{ mut s := new Shelf(new [&N], none)\n s.items.push(&*x.p)\n s.best = some(&*x.p) }"));
    assert!(o.all_proven("main", RtKind::LifetimeCheck));
    // while the shelf lives, its links are stored links
    assert_eq!(reasons_of("mut s := new Shelf(new [&N], none)\n s.items.push(&*x.p)"), vec![ReasonKind::StoredLink]);
    // the links move with the owner
    let moved =
        "mut t := new Shelf(new [&N], none)\n { mut s := new Shelf(new [&N], none)\n s.best = some(&*x.p)\n t = s }";
    assert_eq!(reasons_of(moved), vec![ReasonKind::StoredLink]);
}

#[test]
fn links_stored_behind_a_parameter_are_followed_by_the_caller() {
    let put = "u0 put(&mut Shelf s, &N n) { s.items.push(n)\n s.best = some(n) }\n";
    let program = |body: &str| format!("{put}{}", main_with(body));
    let o = run(&program("{ mut s := new Shelf(new [&N], none)\n put(&mut *s, &*x.p) }"));
    assert!(o.all_proven("main", RtKind::LifetimeCheck), "the shelf is gone");
    let o = run(&program("mut s := new Shelf(new [&N], none)\n put(&mut *s, &*x.p)"));
    assert_eq!(o.reasons("main", RtKind::LifetimeCheck), vec![ReasonKind::StoredLink], "the shelf holds the link");
}

#[test]
fn links_lost_by_callees_and_destructors_keep_the_checks() {
    // a callee that is given a value with links and stores one of them in a global
    let lose = "u0 lose(Pair c) { G = some(c.a) }\n";
    let o = run(&format!("{lose}{}", main_with("{ c := Pair(&*x.p, 0)\n lose(c) }")));
    assert!(!o.all_proven("main", RtKind::LifetimeCheck));
    // a callee that reads the link out of the value it is given a link to
    let peek = "u0 peek(&Shelf s) { G = s.best }\n";
    let o = run(&format!("{peek}{}", main_with("{ mut s := new Shelf(new [&N], some(&*x.p))\n peek(&*s) }")));
    assert!(!o.all_proven("main", RtKind::LifetimeCheck));
    // a destructor is such a callee
    let keeper = "struct Keeper(&N n)\nimpl Keeper { @implicit pub u0 drop(Self self) { G = some(self.n) } }\n";
    let o = run(&format!("{keeper}{}", main_with("{ k := Keeper(&*x.p) }")));
    assert!(!o.all_proven("main", RtKind::LifetimeCheck));
}

/// A link variable whose address a callee keeps may be changed behind the function's back: what the function
/// assigns to it afterwards does not say where it points (regression: the check through `h` was proven).
#[test]
fn a_link_variable_that_other_code_can_write_is_not_trusted() {
    let src = "struct Node(i32 v, ?*mut Node next)\nstruct Stash(?&mut &mut Node slot, ?*mut Node spare)\n\
               u0 stash(&mut Stash st, &mut &mut Node r) { st.slot = some(r) }\n\
               u0 poke(&mut Stash st) { if some(r) = st.slot { if some(n) = &mut st.spare { *r = n } } }\n\
               &Node child(&Stash st) { &*(st.spare?!).next?! }\n\
               u8 main() { mut st := Stash(none, some(new Node(1, some(new Node(2, none)))))\n \
               mut a := new Node(3, none)\n mut b := new Node(4, some(new Node(5, none)))\n \
               mut &mut Node h = &mut *a\n stash(&mut st, &mut h)\n h = &mut *b\n &Node inner = child(&st)\n \
               poke(&mut st)\n h.next = none\n inner.v as u8 }";
    let o = run(src);
    let overwrite = o.verdicts("main", RtKind::LifetimeCheck);
    assert!(overwrite.iter().any(|v| matches!(v, Verdict::Residual(_))), "{overwrite:?}");
}

/// A list with a recursive `append`; `touch` writes the `next` of some node through a link, which ends the fact that
/// `n.next` is `none` in the `else` branch (D132), so the store destroys a value the analysis does not know, and the
/// regions decide its check.
const LIST: &str = "struct Node(i32 v, ?*mut Node next)\n\
                    u0 touch() { mut t := new Node(0, none)\n &mut Node l = &mut *t\n l.next = none }\n\
                    u0 append(&mut Node n, *mut Node tail) { if some(nx) = &mut n.next { append(nx, tail) } \
                    else { touch()\n n.next = some(tail) } }\n";

/// Cutting a list in two while no link points into it leaves two regions: both parts can be passed to `append`,
/// whose parameter regions are then closed.
#[test]
fn moves_without_links_keep_regions_apart() {
    let o = run(&format!(
        "{LIST}u8 main() {{ mut h := new Node(1, some(new Node(2, none)))\n ?*mut Node rest = h.next\n mut r := rest?!\n \
         append(&mut *r, h)\n 0 }}"
    ));
    assert!(o.all_proven("append", RtKind::LifetimeCheck));
}

/// With a link into the list at the cut, the parts stay one class: the link may point into either.
#[test]
fn moves_under_a_link_merge_the_regions() {
    // (without the object invariants: their window check executes `touch` as a part of `append` and so knows that
    // the overwritten slot is still empty, which proves the check another way)
    let src = format!(
        "{LIST}u8 main() {{ mut h := new Node(1, some(new Node(2, none)))\n &Node l = &*h.next?!\n \
         ?*mut Node rest = h.next\n mut r := rest?!\n append(&mut *r, h)\n l.v as u8 }}"
    );
    let o = run_with(&src, super::super::Settings { object_invariants: false, ..HbcMode::Optimized.into() });
    assert!(!o.all_proven("append", RtKind::LifetimeCheck));
}
