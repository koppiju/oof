//! Links derived from the bindings of `lock` blocks on shared-mutable storage do not outlive their blocks
//! (`lock_links`): stores into holders that outlive the block, escapes, and the cases that stay allowed.

use super::*;

const WORLD: &str = "struct World([i64] v, i64 n)\nstruct Pair(&i64 a, i64 b)\n";

/// The messages of the errors of `lock_links` for `body` (after the declarations of [`WORLD`]).
fn leaks(body: &str) -> Vec<String> {
    let o = run(&format!("{WORLD}{body}"));
    o.errors().into_iter().filter(|m| m.contains("outlives its `lock` block")).collect()
}

/// The labels of the single error of `lock_links` for `body`.
fn labels(body: &str) -> Vec<String> {
    let o = run(&format!("{WORLD}{body}"));
    let errors: Vec<_> = o.hbc.diags.iter().filter(|d| d.msg.contains("outlives its `lock` block")).collect();
    assert_eq!(errors.len(), 1, "{:?}", o.errors());
    errors[0].labels.iter().map(|l| l.msg.clone()).collect()
}

fn main_with(f: &str) -> String {
    format!("{f}\nu8 main() {{ sync World w = World([1], 2)\n peek(&w)\n 0 }}")
}

#[test]
fn a_link_kept_in_an_outer_variable_is_an_error_with_all_locations() {
    let src = main_with(
        "u0 peek(&sync World w) { mut &i64 keep = &0\n lock *w as r { keep = &r.n }\n i64 s = *keep }",
    );
    assert_eq!(
        leaks(&src),
        ["a link into the storage locked as `r` outlives its `lock` block: `keep` still holds it when the block ends"]
    );
    let labels = labels(&src);
    for expected in [
        "`r` is bound here",
        "the link into the locked storage is created here (`&r.n`)",
        "the link is stored into `keep` here",
        "`keep` is declared here",
        "`keep` is used here, after the lock is released",
    ] {
        assert!(labels.iter().any(|l| l.contains(expected)), "{expected}: {labels:?}");
    }
}

#[test]
fn write_locks_and_globals_are_checked_too() {
    let write = "u0 peek(&mut sync World w) { mut &mut i64 keep = &mut 0
                 lock *w as mut x { keep = &mut x.n }
                 *keep = 1 }
                 u8 main() { sync World w = World([1], 2)\n peek(&mut w)\n 0 }";
    assert_eq!(leaks(write).len(), 1, "{:?}", leaks(write));
    let global = "sync World g = World([1], 2)
                  u8 main() { mut &i64 keep = &0\n lock g as r { keep = &r.n }\n i64 s = *keep\n 0 }";
    assert_eq!(leaks(global).len(), 1);
}

#[test]
fn links_stored_into_carriers_and_outer_storage_are_errors() {
    let cases = [
        // a field of an outer struct, an outer growable array, an outer optional
        "mut Pair p = Pair(&0, 1)\n lock *w as r { p.a = &r.n }\n i64 s = *p.a",
        "mut [&i64] keep = []\n lock *w as r { keep.push(&r.n) }\n i64 s = *keep[0]",
        "mut ?&i64 keep = none\n lock *w as r { keep = some(&r.n) }\n if some(k) = keep { i64 s = *k }",
        // an element of the locked array, through a slice
        "mut []i64 keep = [1, 2][..]\n lock *w as r { keep = r.v[..] }\n i64 s = keep[0]",
        // the binding itself, copied
        "mut &World keep = &World([], 0)\n lock *w as r { keep = &r }\n i64 s = keep.n",
    ];
    for c in cases {
        let src = main_with(&format!("u0 peek(&sync World w) {{ {c} }}"));
        assert_eq!(leaks(&src).len(), 1, "{c}: {:?}", run(&format!("{WORLD}{src}")).errors());
    }
}

#[test]
fn links_returned_by_methods_and_escaping_links_are_errors() {
    // a method returning a link into its receiver
    let method = "impl World { &i64 .count() { &this.n } }
                  u0 peek(&sync World w) { mut &i64 keep = &0\n lock *w as r { keep = r.count() }\n i64 s = *keep }";
    assert_eq!(leaks(&main_with(method)).len(), 1);
    // returned out of the function
    let returned = "&i64 peek_link(&sync World w) { lock *w as r { return &r.n }\n &0 }
                    u0 peek(&sync World w) { i64 s = *peek_link(w) }";
    let errors = leaks(&main_with(returned));
    assert!(errors.iter().any(|e| e.ends_with("it is returned")), "{errors:?}");
    // passed to a function that stores it behind another parameter
    let stored = "u0 put(&mut Pair p, &i64 l) { p.a = l }
                  u0 peek(&sync World w) { mut Pair p = Pair(&0, 1)\n lock *w as r { put(&mut p, &r.n) }\n i64 s = *p.a }";
    let errors = leaks(&main_with(stored));
    assert_eq!(errors.len(), 1, "{errors:?}");
}

#[test]
fn values_copied_out_and_links_used_inside_are_fine() {
    let cases = [
        "mut i64 keep = 0\n lock *w as r { keep = r.n }\n i64 t = keep",
        "mut i64 s = 0\n lock *w as r { l := &r.n\n for x in r.v[..] { s += x }\n s += *l }\n i64 t = s",
        // a link to outer storage stored inside the block, and a link of the block that is overwritten before its end
        "mut &i64 keep = &0\n i64 o = 5\n lock *w as r { keep = &r.n\n i64 m = *keep\n keep = &o }\n i64 s = *keep",
        // an inner block's release does not end the links of the outer binding
        "sync i64 c = 0\n lock *w as r { mut &i64 k = &0\n lock c as v { k = &r.n }\n i64 s = *k }",
    ];
    for c in cases {
        let src = main_with(&format!("u0 peek(&sync World w) {{ {c} }}"));
        assert!(leaks(&src).is_empty(), "{c}: {:?}", leaks(&src));
    }
}

#[test]
fn a_link_of_an_inner_block_kept_in_the_outer_block_is_an_error() {
    let src = main_with(
        "u0 peek(&sync World w) { sync i64 c = 0
         lock *w as r { mut &i64 k = &0\n lock c as v { k = &v }\n i64 s = *k } }",
    );
    assert_eq!(
        leaks(&src),
        ["a link into the storage locked as `v` outlives its `lock` block: `k` still holds it when the block ends"]
    );
}

#[test]
fn links_leaving_through_block_values_early_exits_and_bindings_are_errors() {
    let cases = [
        // the value of the `lock` expression, and of a `break` out of a loop around it
        "k := lock *w as r { &r.n }\n i64 s = *k",
        "k := loop { lock *w as r { break &r.n } }\n i64 s = *k",
        // a `break` leaving the block early, a `continue` that reaches the use on the next iteration
        "mut &i64 keep = &0\n for _ in 0..3 { lock *w as r { keep = &r.n\n break } }\n i64 s = *keep",
        "mut &i64 keep = &0\n for i in 0..3 { if i == 2 { i64 s = *keep }\n lock *w as r { keep = &r.n\n continue } }",
        // an element link of a `for` loop over the locked array
        "mut &i64 keep = &0\n lock *w as r { for e in &r.v { keep = e } }\n i64 s = *keep",
    ];
    for c in cases {
        let src = main_with(&format!("u0 peek(&sync World w) {{ {c} }}"));
        assert_eq!(leaks(&src).len(), 1, "{c}: {:?}", run(&format!("{WORLD}{src}")).errors());
    }
}

#[test]
fn links_through_generic_callees_and_several_targets_are_errors() {
    // a generic identity and a generic store into a growable array the caller holds
    let generic = "T id[T](T x) { x }
                   u0 put[T](&mut [T] a, T x) { a.push(x) }
                   u0 peek(&sync World w) { mut &i64 keep = &0\n mut [&i64] all = []
                   lock *w as r { keep = id(&r.n)\n put(&mut all, &r.n) }
                   i64 s = *keep + *all[0] }";
    assert_eq!(leaks(&main_with(generic)).len(), 2, "{:?}", leaks(&main_with(generic)));
    // a `lock` block with two targets: the link of the second binding is checked like the first
    let several = "sync World a = World([1], 2)\nsync World b = World([3], 4)
                   u8 main() { mut &i64 keep = &0\n lock a as x, b as y { keep = &y.n }\n i64 s = *keep\n 0 }";
    assert_eq!(
        leaks(several),
        ["a link into the storage locked as `y` outlives its `lock` block: `keep` still holds it when the block ends"]
    );
}

/// `Reader` holds a link to a `Holder` of a link, which its destructor follows.
const READER: &str = "struct Holder(?&mut i64 r)
                      struct Reader(?&mut Holder h)
                      impl Reader { @implicit pub u0 drop(Self self) { if some(h) = self.h { if some(r) = h.r { *r += 1 } } } }\n";

#[test]
fn an_early_exit_destroys_the_values_of_the_block_before_the_release() {
    for exit in ["return", "break", "continue", "q := o else return\n discard q", "if x.n > 1 { return }"] {
        let src = main_with(&format!(
            "{READER}u0 peek(&mut sync World w) {{ mut ?i64 o = none\n for _ in 0..2 {{ lock *w as mut x {{
             mut h := Holder(some(&mut x.n))\n mut r := Reader(none)\n r.h = some(&mut h)\n {exit} }} }} }}"
        ))
        .replace("peek(&w)", "peek(&mut w)");
        assert_eq!(run(&format!("{WORLD}{src}")).errors(), Vec::<String>::new(), "{exit}");
    }
}

#[test]
fn a_link_that_a_later_destructor_may_read_outlives_the_block() {
    let peek = |values: &str, exit: &str| {
        main_with(&format!(
            "{READER}u0 peek(&mut sync World w) {{ {values}
             lock *w as mut x {{ h.r = some(&mut x.n)\n {exit} }} }}"
        ))
        .replace("peek(&w)", "peek(&mut w)")
    };
    // `h` has no destructor, but that of `r` reads the link through it, whichever is destroyed first
    let values = "mut h := Holder(none)\n mut r := Reader(none)\n r.h = some(&mut h)";
    assert_eq!(leaks(&peek(values, "return")).len(), 1);
    assert_eq!(leaks(&peek(values, "")).len(), 1);
    let labels = labels(&peek(values, "return"));
    let expected = "the destructor of `r` runs after the lock is released and may read the link";
    assert!(labels.iter().any(|l| l == expected), "{labels:?}");
    // without a destructor, `h` ends right after the release
    assert_eq!(leaks(&peek("mut h := Holder(none)", "return")), Vec::<String>::new());
}
