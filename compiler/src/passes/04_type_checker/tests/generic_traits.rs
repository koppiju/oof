//! Generic traits (D225): trait parameters, opaque return types, impls naming the arguments, calls on known types,
//! and `for` loops over types implementing the iterator traits.

use super::*;

/// A counter (an iterator of numbers) and a bag of numbers iterated by link.
const COUNTER: &str = "struct Counter(u32 n)\n\
    impl Iterator[u32] for Counter { ?u32 mut.next() { if this.n == 0 { return none }\n this.n -= 1\n this.n } }\n\
    struct Bag([u32] items)\n\
    struct BagIter(&Bag bag, usize i)\n\
    impl Iterator[&u32] for BagIter { ?&u32 mut.next() { []u32 s = this.bag.items[..]\n i := this.i\n \
    if i >= s.len { return none }\n this.i = i + 1\n &s[i] } }\n\
    impl Iterable[&u32] for Bag { BagIter .iter() { BagIter(this, 0) } }\n";

#[test]
fn calls_on_known_types_take_the_arguments_from_the_impl() {
    let t = ok(&format!(
        "{COUNTER}u8 main() {{ mut c := Counter(3)\n a := c.next()\n b := Bag([1])\n mut it := b.iter()\n x := it.next()\n 0 }}"
    ));
    assert_eq!(local_ty(&t, "a"), "?u32");
    assert_eq!(local_ty(&t, "x"), "?&u32");
}

#[test]
fn for_loops_use_the_iterator_traits() {
    let t = ok(&format!(
        "{COUNTER}u8 main() {{ mut u32 s = 0\n for n in Counter(3) {{ s += n }}\n b := Bag([1, 2])\n \
         for x in &b {{ s += *x }}\n for &y in b {{ s += *y }}\n mut c := Counter(5)\n \
         for z in &mut c {{ if z == 2 {{ break }} }}\n v := for w in c {{ w }}\n 0 }}"
    ));
    assert_eq!(local_ty(&t, "n"), "u32");
    assert_eq!(local_ty(&t, "x"), "&u32");
    assert_eq!(local_ty(&t, "y"), "&u32");
    assert_eq!(local_ty(&t, "z"), "u32");
    assert_eq!(local_ty(&t, "v"), "[u32]");
    let loops = main_body(&t).exprs.iter().filter(|e| matches!(e.kind, ExprKind::For { iter: ForIter::Next { .. }, .. }));
    assert_eq!(loops.count(), 5);
}

#[test]
fn impls_name_the_arguments_of_generic_traits() {
    err("struct S(u8 v)\nimpl Iterator for S { ?u8 mut.next() { none } }\nu8 main() { 0 }", "takes 1 type argument(s), but 0");
    err("struct S(u8 v)\nimpl Clone[u8] for S { Self .clone() { S(1) } }\nu8 main() { 0 }", "takes 0 type argument(s), but 1");
    err(
        "struct S(u8 v)\nimpl Iterator[u16] for S { ?u8 mut.next() { none } }\nu8 main() { 0 }",
        "does not match its declaration",
    );
}

#[test]
fn opaque_return_types_must_implement_the_named_trait() {
    let src = "struct S(u8 v)\nstruct NotIter(u8 v)\nimpl Iterable[u8] for S { NotIter .iter() { NotIter(1) } }\nu8 main() { 0 }";
    err_labeled(src, "returns `NotIter`, which does not implement `Iterator[u8]`", &["to return some `Iterator[u8]`"]);
    let wrong = "struct S(u8 v)\nstruct It(u8 v)\nimpl Iterator[u16] for It { ?u16 mut.next() { none } }\n\
                 impl Iterable[u8] for S { It .iter() { It(1) } }\nu8 main() { 0 }";
    err(wrong, "returns `It`, which does not implement `Iterator[u8]`");
}

#[test]
fn generic_traits_are_not_bounds_yet() {
    err("trait Src[T] { ?T mut.get() }\nu0 f[I: Src](I i) { }\nu8 main() { 0 }", "cannot be a bound yet");
    err("trait Src[T: Copy] { ?T mut.get() }\nu8 main() { 0 }", "cannot have bounds yet");
}

#[test]
fn containers_without_into_iterator_are_not_consumed() {
    let src = format!("{COUNTER}u8 main() {{ b := Bag([1])\n for x in b {{ }}\n 0 }}");
    err(&src, "a `for` loop cannot consume a value of type `Bag`");
    assert!(fixed(&src, "cannot consume").contains("for x in &b"));
}

#[test]
fn iterating_mutably_needs_a_mutable_place() {
    let src = "struct S(u8 v)\nstruct It(&mut S s)\nimpl Iterator[u8] for It { ?u8 mut.next() { none } }\n\
               impl IterableMut[u8] for S { It mut.iter_mut() { It(this) } }\n\
               u8 main() { s := S(1)\n for x in &mut s { }\n 0 }";
    err(src, "cannot iterate mutably over this place");
    err(&format!("{COUNTER}u8 main() {{ b := Bag([1])\n for x in &mut b {{ }}\n 0 }}"), "cannot iterate over a link");
}
