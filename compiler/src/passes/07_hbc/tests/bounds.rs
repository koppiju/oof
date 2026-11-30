//! Bounds checks (`B`).

use super::*;

#[test]
fn bounds_loop_over_length() {
    let o = run("i32 sum([]i32 a) { mut s := 0\n for i in 0..a.len { s += a[i] }\n s }\nu8 main() { 0 }");
    assert!(o.all_proven("sum", RtKind::BoundsCheck));
}

#[test]
fn bounds_element_loop() {
    let o = run("i32 sum([]i32 a) { mut s := 0\n for &x in a { s += *x }\n s }\nu8 main() { 0 }");
    assert!(o.all_proven("sum", RtKind::BoundsCheck));
    // copies of the elements (D94): the length is read once, each access checks the current length
    let o = run("i32 sum([]i32 a) { mut s := 0\n for x in a { s += x }\n s }\nu8 main() { 0 }");
    assert!(o.all_proven("sum", RtKind::BoundsCheck));
    let o = run("i32 sum([i32] a) { mut s := 0\n for x in a { s += x }\n s }\nu8 main() { 0 }");
    assert!(o.all_proven("sum", RtKind::BoundsCheck));
}

#[test]
fn bounds_loop_with_mutated_index_stays() {
    let o = run(
        "i32 sum([]i32 a) { mut s := 0\n mut i := 0usize\n while i < 5 { s += a[i]\n i += 1 }\n s }\nu8 main() { 0 }",
    );
    assert_eq!(o.reasons("sum", RtKind::BoundsCheck), vec![ReasonKind::DynamicIndex]);
}

#[test]
fn bounds_constant_index_into_array() {
    let o = run("u8 main() { a := [1, 2, 3]\n mut i := 1usize\n x := a[i]\n 0 }");
    // `i` is a constant here: proven by the constant facts
    assert!(o.all_proven("main", RtKind::BoundsCheck));
}

#[test]
fn bounds_loop_over_other_sequence_stays() {
    let o = run("i32 f([]i32 a, []i32 b) { mut s := 0\n for i in 0..a.len { s += b[i] }\n s }\nu8 main() { 0 }");
    assert!(!o.reasons("f", RtKind::BoundsCheck).is_empty());
}

/// A local whose address is taken may change through the link: a call or a write through a dereference ends what
/// is known about it.
#[test]
fn bounds_index_changed_through_a_link_stays() {
    let through_call = "u0 bump(&mut usize p) { *p = 100 }\n\
                        u8 main() { a := [1, 2, 3]\n mut i := 0usize\n if i < a.len { bump(&mut i)\n x := a[i] }\n 0 }";
    assert_eq!(run(through_call).reasons("main", RtKind::BoundsCheck), vec![ReasonKind::DynamicIndex]);
    let through_write = "u8 main() { a := [1, 2, 3]\n mut j := 0usize\n r := &mut j\n \
                         if j < a.len { *r = 50\n x := a[j] }\n 0 }";
    assert_eq!(run(through_write).reasons("main", RtKind::BoundsCheck), vec![ReasonKind::DynamicIndex]);
    // without a write through the link the check is still proven
    let no_write = "u8 main() { a := [1, 2, 3]\n mut j := 0usize\n r := &mut j\n if j < a.len { x := a[j] }\n 0 }";
    assert!(run(no_write).all_proven("main", RtKind::BoundsCheck));
}


/// User destructors are implicit calls: destroying a value whose destructor may write through a stored link ends
/// what is known about the locals whose address is taken.
#[test]
fn bounds_index_changed_by_a_destructor_stays() {
    let src = "struct Bumper(&mut usize p)\nimpl Bumper { @implicit pub u0 drop(Self self) { *self.p = 100 } }\n\
               u8 main() { a := [1, 2, 3]\n mut i := 0usize\n \
               if i < a.len { { b := Bumper(&mut i) }\n x := a[i] }\n 0 }";
    assert_eq!(run(src).reasons("main", RtKind::BoundsCheck), vec![ReasonKind::DynamicIndex]);
}

/// The facts of a loop condition survive the death of its temporaries (the length read by the condition).
#[test]
fn bounds_while_loop_over_field_length() {
    let o = run("@copy struct O(i64 id)\nstruct S([O] v)\n\
                 impl S { u1 .has(i64 id) { mut usize i = 0\n while i < this.v.len { if this.v[i].id == id { return true }\n i += 1 }\n false } }\n\
                 u8 main() { 0 }");
    assert!(o.all_proven("has", RtKind::BoundsCheck));
}


/// Writing an element leaves the length of the sequence as it is: a loop that fills a slice or copies between two
/// slices needs no bounds check.
#[test]
fn bounds_writes_to_elements_keep_the_length() {
    let o = run("u0 fill([]mut i32 a) { for i in 0..a.len { a[i] = 0 } }\nu8 main() { 0 }");
    assert!(o.all_proven("fill", RtKind::BoundsCheck));
    let copy = "u0 copy([]mut i32 d, []i32 s) { for i in 0..d.len { if i < s.len { d[i] = s[i] } } }\nu8 main() { 0 }";
    assert!(run(copy).all_proven("copy", RtKind::BoundsCheck));
}

/// Replacing the sequence ends what is known about its length, also through an element that may be the same one.
#[test]
fn bounds_replacing_the_sequence_stays() {
    let o = run("i32 f([]i32 a, []i32 b) { mut s := a\n mut x := 0\n for i in 0..s.len { s = b\n x = s[i] }\n x }\n\
                 u8 main() { 0 }");
    assert_eq!(o.reasons("f", RtKind::BoundsCheck), vec![ReasonKind::DynamicIndex]);
    let o = run("i32 f(usize j) { mut [[i32]; 2] v = [new [1], new [2]]\n mut x := 0\n \
                 for i in 0..v[0].len { v[j] = new [i32]\n x = v[0][i] }\n x }\nu8 main() { 0 }");
    assert!(!o.reasons("f", RtKind::BoundsCheck).is_empty());
}

/// A call cannot change the length of a slice (it is part of the slice value): comparisons through `Ord` between
/// accesses keep the proof.
#[test]
fn bounds_calls_keep_the_length_of_a_slice() {
    let src = "@copy struct P(i32 v)\nimpl Ord for P { Ordering .cmp(&P o) { Ordering::Less } }\n\
               u1 f([]P s, &P x, usize m) { if m < s.len { if s[m] < *x { return true }\n return s[m] > *x }\n false }\n\
               u8 main() { 0 }";
    assert!(run(src).all_proven("f", RtKind::BoundsCheck));
}
