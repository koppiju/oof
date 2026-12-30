//! Bounds checks (`B`).

use super::*;
use crate::datastructures::ir::ast::BinOp;
use crate::datastructures::ir::mir::{Rvalue, StatementKind};
use crate::datastructures::types::ty::{TyId, TyKind};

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

/// A `push` leaves its array not empty: the element just pushed is at `len - 1`; a `pop` after it may empty it again.
#[test]
fn bounds_last_element_after_push() {
    let o = run("i64 f(mut [i64] v) { v.push(1)\n v[v.len - 1] }\nu8 main() { 0 }");
    assert!(o.all_proven("f", RtKind::BoundsCheck));
    let o = run("i64 f(mut [i64] v) { v.push(1)\n discard v.pop()\n v[0] }\nu8 main() { 0 }");
    assert_eq!(o.reasons("f", RtKind::BoundsCheck), vec![ReasonKind::DynamicIndex]);
}

/// A `pop` of an array in a local that links point into shortens the array read through a link with an unknown
/// target (`r := idv(&mut v)`): the index into `*r` keeps its check; the array's own last element stays proven.
#[test]
fn bounds_pop_through_the_array_reaches_links_to_it() {
    let idv = "&mut [u8] idv(&mut [u8] p) { p }\n";
    let o = run(&format!(
        "{idv}u8 f() {{ mut [u8] v := [1u8]\n r := idv(&mut v)\n \
         if 0 < (*r).len {{ discard v.pop()\n return (*r)[0] }}\n 0 }}\n\
         u8 g() {{ mut [u8] v := [1u8]\n r := idv(&mut v)\n v.push(2)\n v[v.len - 1] }}\nu8 main() {{ 0 }}"
    ));
    assert_eq!(o.reasons("f", RtKind::BoundsCheck), vec![ReasonKind::DynamicIndex]);
    assert!(o.all_proven("g", RtKind::BoundsCheck));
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


/// A slice of an array stored in a local points into the local's storage like a link: a write through the slice (an
/// element of a slice is named without a dereference) or a call given the slice changes the array.
#[test]
fn bounds_array_changed_through_a_slice_stays() {
    let write = "u8 main() { mut a := [0usize, 0]\n []mut usize s = a[..]\n v := new [1, 2]\n \
                 if a[0] < v.len { s[0] = 9\n x := v[a[0]] }\n 0 }";
    let index = vec![ReasonKind::DynamicIndex];
    assert_eq!(run(write).reasons("main", RtKind::BoundsCheck), [index.clone(), index.clone()].concat());
    let call = "u0 zap([]mut usize s) { s[0] = 9 }\n\
                u8 main() { mut a := [0usize, 0]\n v := new [1, 2]\n \
                if a[0] < v.len { zap(a[..])\n x := v[a[0]] }\n 0 }";
    assert_eq!(run(call).reasons("main", RtKind::BoundsCheck), index);
    // without the slice the array changes only by writes naming it
    let none = "u0 zap([]mut usize s) { s[0] = 9 }\n\
                u8 main() { mut a := [0usize, 0]\n v := new [1, 2]\n mut b := [0usize]\n \
                if a[0] < v.len { zap(b[..])\n x := v[a[0]] }\n 0 }";
    assert!(run(none).all_proven("main", RtKind::BoundsCheck));
}

/// The length of a slice is part of its value: a callee given a link to a slice local may overwrite it with a
/// shorter one, which ends what is known about its length; one that writes no slice keeps it.
#[test]
fn bounds_slice_overwritten_through_a_link_stays() {
    let cut = "u0 cut(&mut []i32 p) { *p = (*p)[..1] }\n\
               u8 main() { a := new [1, 2, 3]\n mut []i32 s = a[..]\n n := s.len\n cut(&mut s)\n x := s[n - 1]\n 0 }";
    assert_eq!(run(cut).reasons("main", RtKind::BoundsCheck), vec![ReasonKind::DynamicIndex]);
    let look = "i32 look(&mut []i32 p) { (*p)[0] }\n\
                u8 main() { a := new [1, 2, 3]\n mut []i32 s = a[..]\n n := s.len\n discard look(&mut s)\n \
                x := s[n - 1]\n 0 }";
    assert!(run(look).all_proven("main", RtKind::BoundsCheck));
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

/// The facts of the left operand of `&&` hold in the body of the condition: the two lengths of a loop over two
/// slices are both known.
#[test]
fn bounds_conjunctions_keep_both_sides() {
    let src = "u0 copy([]mut i32 d, []i32 s) { mut usize i = 0\n while i < d.len && i < s.len { d[i] = s[i]\n i += 1 } }\n\
               u8 main() { 0 }";
    assert!(run(src).all_proven("copy", RtKind::BoundsCheck));
    let src = "i32 f([]i32 a, usize i) { if 0 < a.len && i < a.len { a[i] } else { 0 } }\nu8 main() { 0 }";
    assert!(run(src).all_proven("f", RtKind::BoundsCheck));
    // a disjunction does not make either side hold
    let src = "i32 f([]i32 a, usize i, u1 b) { if i < a.len || b { a[i] } else { 0 } }\nu8 main() { 0 }";
    assert!(!run(src).all_proven("f", RtKind::BoundsCheck));
}

/// A boolean that holds a comparison where it is `true` and is `false` otherwise keeps the comparison, also across
/// other branches; one that may be `true` without the comparison does not.
#[test]
fn bounds_booleans_carry_comparisons() {
    let src = "i32 f([]i32 a, usize i, u1 x) { mut c := false\n if x { c = i < a.len }\n if c { a[i] } else { 0 } }\n\
               u8 main() { 0 }";
    assert!(run(src).all_proven("f", RtKind::BoundsCheck));
    let src = "i32 f([]i32 a, usize i, u1 x) { mut c := true\n if x { c = i < a.len }\n if c { a[i] } else { 0 } }\n\
               u8 main() { 0 }";
    assert!(!run(src).all_proven("f", RtKind::BoundsCheck));
    // the negation of a comparison: `!(i >= a.len)` is `i < a.len`
    let src = "i32 f([]i32 a, usize i) { if !(i >= a.len) { a[i] } else { 0 } }\nu8 main() { 0 }";
    assert!(run(src).all_proven("f", RtKind::BoundsCheck));
    // the `false` edge of `i >= a.len`
    let src = "i32 f([]i32 a, usize i) { if i >= a.len { return 0 }\n a[i] }\nu8 main() { 0 }";
    assert!(run(src).all_proven("f", RtKind::BoundsCheck));
}

/// Whether every slice `p[lo..hi]` of the function `f` has its bounds check removed.
fn slices_unchecked(o: &Out, f: &str) -> bool {
    let body = &o.mir.bodies[&o.def(f)];
    let slices = body.blocks.iter().flat_map(|b| &b.statements).filter_map(|st| match &st.kind {
        StatementKind::Assign(_, Rvalue::SliceOf { checked, .. }) => Some(*checked),
        _ => None,
    });
    let checked: Vec<bool> = slices.collect();
    !checked.is_empty() && checked.iter().all(|c| !c)
}

/// The bounds of a slice are proven from the order facts: a prefix or suffix of a known length, an inner range.
#[test]
fn bounds_of_slices_are_proven() {
    let src = "u1 f([]char s, []char p) { if p.len > s.len { return false }\n t := s[..p.len]\n t.len == p.len }\n\
               u8 main() { 0 }";
    assert!(slices_unchecked(&run(src), "f"));
    let src = "[]char f([]char s, usize k) { if k > s.len { return s }\n s[s.len - k..] }\nu8 main() { 0 }";
    assert!(slices_unchecked(&run(src), "f"));
    let src = "[]char f([]char s, usize a, usize b) { if a <= b && b <= s.len { s[a..b] } else { s } }\nu8 main() { 0 }";
    assert!(slices_unchecked(&run(src), "f"));
    let src = "u8 f() { a := [1u8, 2, 3]\n t := a[1..]\n t[0] }\nu8 main() { 0 }";
    assert!(slices_unchecked(&run(src), "f"));
    // without the facts the check stays
    let src = "[]char f([]char s, usize k) { s[..k] }\nu8 main() { 0 }";
    assert!(!slices_unchecked(&run(src), "f"));
    let src = "[]char f([]char s, usize a, usize b) { if b <= s.len { s[a..b] } else { s } }\nu8 main() { 0 }";
    assert!(!slices_unchecked(&run(src), "f"));
}

/// A guard on a positive constant: `1 <= s.len` makes `s[..1]` safe, also as the right operand of `&&`.
#[test]
fn bounds_constant_guards() {
    let src = "[]char f([]char s, usize i) { if i == 0 && 1 <= s.len { return s[..1] }\n s }\nu8 main() { 0 }";
    assert!(slices_unchecked(&run(src), "f"));
    let src = "char f([]char s, usize i) { if i > 0 && i <= s.len { s[i - 1] } else { 'x' } }\nu8 main() { 0 }";
    assert!(run(src).all_proven("f", RtKind::BoundsCheck));
}

/// Further shapes of guards: a length read into a local, a constant index after a comparison with 0, a negated
/// boolean on an early return, and element writes through a link between the guard and the access.
#[test]
fn bounds_guard_shapes() {
    let alias = "struct S([i32] v)\nu0 f(&mut S s, usize i) { n := s.v.len\n if i < n { s.v[i] = 0 } }\nu8 main() { 0 }";
    assert!(run(alias).all_proven("f", RtKind::BoundsCheck));
    let constant = "i32 f([i32] items) { if 0 < items.len { items[0] } else { 0 } }\nu8 main() { 0 }";
    assert!(run(constant).all_proven("f", RtKind::BoundsCheck));
    let negated = "i32 f([]i32 a, usize i) { c := i < a.len && 0 < i\n if !c { return 0 }\n a[i] }\nu8 main() { 0 }";
    assert!(run(negated).all_proven("f", RtKind::BoundsCheck));
    let early = "i32 f([]i32 a, usize i) { ok := i < a.len\n if ok {} else { return 0 }\n a[i] }\nu8 main() { 0 }";
    assert!(run(early).all_proven("f", RtKind::BoundsCheck));
    let writes = "struct S([i32] v, [i32] w)\nu0 f(&mut S s, usize i) { if i < s.v.len && i < s.w.len { \
                  s.w[i] = 1\n s.v[i] = s.w[i] } }\nu8 main() { 0 }";
    assert!(run(writes).all_proven("f", RtKind::BoundsCheck));
}

/// A push to a local array changes no other length: the loop over an array reached through a link stays proven.
#[test]
fn a_push_to_a_local_array_keeps_other_lengths() {
    let o = run("struct N([u64] adj)\nu64 f(&N n) { mut out := new [u64]\n \
                 for k in 0..n.adj.len { out.push(n.adj[k]) }\n out.len as u64 }\nu8 main() { 0 }");
    assert!(o.all_proven("f", RtKind::BoundsCheck));
}

/// A `pop` through a link may shorten another place's array of the same type: the length read before it is gone.
#[test]
fn a_pop_through_a_link_ends_lengths_of_the_same_type() {
    let o = run("struct H([i64] items)\nu0 f(&mut H h) { n := h.items.len\n l := &mut h.items\n discard l.pop()\n \
                 h.items[n - 1] = 0 }\nu8 main() { 0 }");
    assert_eq!(o.reasons("f", RtKind::BoundsCheck), vec![ReasonKind::DynamicIndex]);
}

/// The length of a local array no link points into survives calls; one whose address is taken does not.
#[test]
fn calls_end_only_lengths_they_can_reach() {
    let o = run("u64 g(u64 x) { x }\nu64 f() { mut v := new [1u64, 2]\n n := v.len\n mut u64 s = 0\n \
                 for i in 0..n { s += g(v[i]) }\n s }\nu8 main() { 0 }");
    assert!(o.all_proven("f", RtKind::BoundsCheck));
    let o = run("u0 shrink(&mut [i64] v) { discard v.pop() }\nu0 f() { mut v := new [1 as i64, 2]\n n := v.len\n \
                 shrink(&mut v)\n v[n - 1] = 0 }\nu8 main() { 0 }");
    assert_eq!(o.reasons("f", RtKind::BoundsCheck), vec![ReasonKind::DynamicIndex]);
}

/// An unsigned remainder by the length is below it; a remainder by another value says nothing about the length.
#[test]
fn a_remainder_by_the_length_is_in_bounds() {
    let o = run("u64 f([]u64 a, usize x) { if a.len == 0 { return 0 }\n a[x % a.len] }\nu8 main() { 0 }");
    assert!(o.all_proven("f", RtKind::BoundsCheck));
    let o = run("u64 f([]u64 a, usize x, usize m) { a[x % m] }\nu8 main() { 0 }");
    assert_eq!(o.reasons("f", RtKind::BoundsCheck), vec![ReasonKind::DynamicIndex]);
}

/// The last part of `j > lo && j <= a.len && a[j - 1] > x` compares an element: the facts of the earlier parts
/// still reach the body (`a[j - 1]` there is proven), and so in `while i < n && src[i] >= 48 && src[i] <= 57`.
#[test]
fn facts_of_earlier_parts_of_a_conjunction_reach_the_body() {
    let o = run("u0 f([]mut i64 a, usize lo, usize i, i64 x) { mut j := i\n \
                 while j > lo && j <= a.len && a[j - 1] > x { a[j - 1] = x\n j -= 1 } }\nu8 main() { 0 }");
    assert!(o.all_proven("f", RtKind::BoundsCheck));
    let o = run("u64 f([]u8 src) { mut i := 0usize\n n := src.len\n mut u64 v = 0\n \
                 while i < n && src[i] >= 48 && src[i] <= 57 { v = v * 10 + (src[i] - 48) as u64\n i += 1 }\n v }\n\
                 u8 main() { 0 }");
    assert!(o.all_proven("f", RtKind::BoundsCheck));
    // the `false` side of the conjunction learns nothing
    let o = run("i64 f([]i64 a, usize j) { if j < a.len && a[j] > 0 { 0 } else { a[j] } }\nu8 main() { 0 }");
    assert_eq!(o.reasons("f", RtKind::BoundsCheck), vec![ReasonKind::DynamicIndex]);
}

/// The hints of the residual bounds checks of `f`.
fn hints(o: &Out, f: &str) -> Vec<String> {
    o.verdicts(f, RtKind::BoundsCheck)
        .into_iter()
        .filter_map(|v| match v {
            Verdict::Residual(r) => r.into_iter().find_map(|r| r.remedy).map(|r| r.hint),
            _ => None,
        })
        .collect()
}

/// The array of a loop that holds its sequence by a link is named as the program writes it, and the hint names the call
/// that may change its length instead of advising the loop that is already there.
#[test]
fn a_check_of_a_loop_over_a_path_names_the_path() {
    let src = "struct Row([i64] c)\nstruct T(*mut Row row)\n@tls mut [[i64]] mine = []\n\
               u0 noise(i64 x) { mine.push(new [x])\n if mine.len > 3 { mine.clear() } }\n\
               i64 f(&T t) { mut n := 0i64\n for x in t.row.c { n +%= x\n noise(x) }\n n }\nu8 main() { 0 }";
    let o = run(src);
    let hints = hints(&o, "f");
    assert!(hints.iter().any(|h| h.contains("arrays of the type of `t.row.c` out of the loop")), "{hints:?}");
}

/// "Test the bound before the index is used" helps only if nothing in the loop may change the length: with a call in
/// the loop and an array whose address is taken, the hint is not given.
#[test]
fn a_bound_hint_needs_a_length_that_survives_the_loop() {
    let o = run("i64 f([]i64 a) { n := 3usize\n mut i64 s = 0\n for i in 0..n { s += a[i] }\n s }\nu8 main() { 0 }");
    assert!(hints(&o, "f").iter().any(|h| h.starts_with("iterate with `for i in 0..a.len`")), "{:?}", hints(&o, "f"));
    let o = run("u0 g(&mut [i64] v) { }\nu0 f() { mut v := new [1 as i64, 2]\n n := v.len\n \
                 for i in 0..n { g(&mut v)\n v[i] = 0 } }\nu8 main() { 0 }");
    assert!(!hints(&o, "f").iter().any(|h| h.starts_with("iterate with")), "{:?}", hints(&o, "f"));
}

/// The length of a new growable array is known from the pushes that built it: a literal, `k` pushes, and a loop that
/// pushes once per round of its counter (`len = i` is kept around the loop; at its end `n <= i`).
#[test]
fn lengths_are_known_from_the_pushes_that_built_the_array() {
    let o = run("u8 main() { mut w := new [1 as i64, 2, 3]\n x := w[2]\n mut v := new [i64]\n \
                 for i in 0..10 { v.push(i as i64) }\n y := v[9]\n 0 }");
    assert!(o.all_proven("main", RtKind::BoundsCheck));
    let o = run("i64 f(usize n) { mut v := new [i64]\n for i in 0..n { v.push(0) }\n mut i64 s = 0\n \
                 for i in 0..n { s += v[i] }\n s }\nu8 main() { 0 }");
    assert!(o.all_proven("f", RtKind::BoundsCheck));
}

/// A push that not every round makes, a `pop`, and a call given the array end what the pushes showed.
#[test]
fn lengths_from_pushes_end_where_they_may_differ() {
    for body in [
        "for i in 0..10 { if i % 2 == 0 { v.push(0) } }",
        "for i in 0..10 { v.push(0) }\n discard v.pop()",
        "for i in 0..10 { v.push(0) }\n shrink(&mut v)",
    ] {
        let o = run(&format!(
            "u0 shrink(&mut [i64] v) {{ discard v.pop() }}\n\
             u8 main() {{ mut v := new [i64]\n {body}\n x := v[9]\n 0 }}"
        ));
        assert_eq!(o.reasons("main", RtKind::BoundsCheck), vec![ReasonKind::DynamicIndex], "{body}");
    }
}

/// A midpoint `lo + (hi - lo) / 2` lies between `lo` and `hi` (below `hi` where `lo < hi`); `(lo + hi) / 2` only where
/// `lo <= hi` is known.
#[test]
fn midpoints_lie_between_their_ends() {
    let o = run("i64 f([]i64 a, usize lo, usize hi: hi <= a.len) { if lo >= hi { return 0 }\n \
                 mid := lo + (hi - lo) / 2\n m2 := (lo + hi) / 2\n a[mid] + a[m2] }\nu8 main() { 0 }");
    assert!(o.all_proven("f", RtKind::BoundsCheck));
    let o =
        run("i64 f([]i64 a, usize lo, usize hi: hi < a.len) { mid := lo + (hi - lo) / 2\n a[mid] }\nu8 main() { 0 }");
    assert!(o.all_proven("f", RtKind::BoundsCheck));
    // without `lo <= hi`, `(lo + hi) / 2` may lie above `hi`
    let o = run("i64 f([]i64 a, usize lo, usize hi: hi < a.len) { m := (lo + hi) / 2\n a[m] }\nu8 main() { 0 }");
    assert_eq!(o.reasons("f", RtKind::BoundsCheck), vec![ReasonKind::DynamicIndex]);
    // `lo` changes between the difference and the midpoint: not a midpoint of anything
    let o = run("i64 f([]i64 a, usize lo0, usize hi: hi < a.len) { mut lo := lo0\n t := hi - lo\n lo = lo + 5\n \
                 mid := lo + t / 2\n a[mid] }\nu8 main() { 0 }");
    assert_eq!(o.reasons("f", RtKind::BoundsCheck), vec![ReasonKind::DynamicIndex]);
}

/// A push to a local array changes no other array, even of the same type and with their addresses taken (and a
/// call that resizes nothing keeps the lengths).
#[test]
fn a_push_to_a_local_array_keeps_other_arrays_of_its_type() {
    let o = run("u0 look(&[i64] v) { }\nu8 main() { mut a := new [i64]\n mut b := new [i64]\n \
                 for i in 0..10 { a.push(0)\n b.push(1) }\n look(&a)\n look(&b)\n x := a[9]\n 0 }");
    assert!(o.all_proven("main", RtKind::BoundsCheck));
    let o = run("u0 look(&[i64] v) { }\nu8 main() { mut a := new [i64]\n mut b := new [i64]\n \
                 for i in 0..10 { a.push(0)\n b.push(1) }\n x := a[9]\n look(&a)\n look(&b)\n 0 }");
    assert!(o.all_proven("main", RtKind::BoundsCheck));
}

/// A fact about an index behind a link survives a call whose write summary cannot write it (`writes`), and ends at
/// one that writes a value of its type.
#[test]
fn index_facts_behind_links_follow_write_summaries() {
    let program = |callee: &str, call: &str| {
        format!(
            "struct S([u64] v, usize i)\n{callee}\n\
             u64 f(&mut S s) {{ if s.i < s.v.len {{ {call}\n s.v[s.i] }} else {{ 0 }} }}\nu8 main() {{ 0 }}"
        )
    };
    assert!(run(&program("u0 c(u64 x) { }", "c(1)")).all_proven("f", RtKind::BoundsCheck));
    let writes = program("u0 c(&mut usize p) { *p = 7 }", "mut k := 0usize\n c(&mut k)");
    assert!(!run(&writes).all_proven("f", RtKind::BoundsCheck));
}

/// A call given `&mut v` keeps the length of `v` where the callee's length summary says it resizes no array of that
/// type (`writes`): also through further callees and through a function pointer whose target is known; a callee
/// that pushes, pops or replaces such an array, directly, through a callee or in a recursion, ends it.
#[test]
fn length_summaries_of_callees() {
    let keeps = [
        "u0 g(&mut [u64] v) { for i in 0..v.len { v[i] += 1 } }",
        "u0 h(&mut [u64] v) { v[0] = 1 }\nu0 g(&mut [u64] v) { if v.len > 0 { h(v) } }",
        "u0 g(&mut [u64] v) { mut own := new [u64]\n own.push(1)\n mut other := new [i64]\n other.push(2) }",
        "u0 h(&mut [u64] v) { }\nu0 g(&mut [u64] v) { fn u0 (&mut [u64]) f = h\n f(v) }",
    ];
    let ends = [
        "u0 g(&mut [u64] v) { discard v.pop() }",
        "u0 h(&mut [u64] v) { v.push(1) }\nu0 g(&mut [u64] v) { h(v) }",
        "u0 g(&mut [u64] v) { *v = new [u64] }",
        "u0 h(&mut [u64] v, u32 k) { discard v.pop()\n if k > 0 { g(v, k - 1) } }\n\
         u0 g(&mut [u64] v, u32 k) { if k > 0 { h(v, k - 1) } }",
        "u0 h(&mut [u64] v) { discard v.pop() }\nu0 g(&mut [u64] v) { fn u0 (&mut [u64]) f = h\n f(v) }",
    ];
    let call = |g: &str| if g.contains("u32 k") { "g(&mut v, 1)" } else { "g(&mut v)" };
    let program = |g: &str| {
        format!("{g}\nu8 main() {{ mut v := new [1 as u64, 2, 3]\n n := v.len\n {}\n x := v[n - 1]\n 0 }}", call(g))
    };
    for g in keeps {
        assert!(run(&program(g)).all_proven("main", RtKind::BoundsCheck), "{g}");
    }
    for g in ends {
        assert_eq!(run(&program(g)).reasons("main", RtKind::BoundsCheck), vec![ReasonKind::DynamicIndex], "{g}");
    }
}

/// A length read through a link with an unknown target (`r := id(&mut s.m)`), or through a slice of a local's array,
/// ends at a direct write that replaces something on the way to it: the handle of a growable array it is an element
/// of (`s = S(..)` for `(*r)[i]`: the inner arrays are not stored inline in the `[[u64]]` that `S` holds), a slice it
/// is an element of (`s = H(b[..])` for `(*r).sl[i]`), or the element itself where the slice is the first step
/// away from the local (`a[0] = ..` for `sl[i]`, and for the link `sl[i]` of `(*sl[i])`). A write of a value that
/// holds none of them (`n = 7`, with a link to `n`) keeps the length.
#[test]
fn lengths_behind_links_end_at_writes_replacing_an_array_or_slice_on_the_way() {
    let idn = "&mut u64 idn(&mut u64 n) { n }\n";
    let in_struct = "struct S([[u64]] m)\n&mut [[u64]] id(&mut [[u64]] m) { m }\n\
                     u64 f(usize i, usize j, mut u64 n) { mut s := S(new [new [1u64, 2, 3]])\n r := id(&mut s.m)\n \
                     k := idn(&mut n)\n if i < r.len { if j < r[i].len { WRITE\n return r[i][j] + *k } }\n 0 }";
    let in_elements = "struct W([u64] idx)\nstruct S([W] ws)\n&mut [W] id(&mut [W] w) { w }\n\
                       u64 f(usize i, usize j, mut u64 n) { mut s := S(new [W(new [1u64, 2, 3])])\n \
                       r := id(&mut s.ws)\n k := idn(&mut n)\n \
                       if i < r.len { if j < r[i].idx.len { WRITE\n return r[i].idx[j] + *k } }\n 0 }";
    let in_slice = "struct H([]mut [u64] sl)\n&mut H id(&mut H h) { h }\n\
                    u64 f(usize i, usize j, mut u64 n) { mut a := [new [1u64, 2, 3]]\n mut b := [new [7u64]]\n \
                    mut s := H(a[..])\n r := id(&mut s)\n k := idn(&mut n)\n \
                    if i < r.sl.len { if j < r.sl[i].len { WRITE\n return r.sl[i][j] + *k } }\n 0 }";
    let of_slice = "u64 f(usize i, usize j, mut u64 n) { mut a := [new [1u64, 2, 3], new [1u64]]\n \
                    []mut [u64] sl = a[..]\n k := idn(&mut n)\n \
                    if i < sl.len { if j < sl[i].len { WRITE\n return sl[i][j] + *k } }\n 0 }";
    let links_of_slice = "u64 f(usize i, usize j, mut u64 n) { mut x := new [1u64, 2, 3]\n mut y := new [7u64]\n \
                          mut a := [&mut x]\n []mut &mut [u64] sl = a[..]\n k := idn(&mut n)\n \
                          if i < sl.len { if j < sl[i].len { WRITE\n return sl[i][j] + *k } }\n 0 }";
    // (the checks that stay after the write: the index into the replaced sequence, and the one into the outer
    // sequence where the write replaces that as well)
    let cases = [
        (in_struct, "s = S(new [new [7u64]])", 2),
        (in_elements, "s = S(new [W(new [7u64])])", 2),
        (in_slice, "s = H(b[..])", 2),
        (of_slice, "a[0] = new [7u64]", 1),
        (links_of_slice, "a[0] = &mut y", 1),
    ];
    for (src, write, checks) in cases {
        let src = format!("{idn}{src}\nu8 main() {{ 0 }}");
        assert!(run(&src.replace("WRITE", "n = 7")).all_proven("f", RtKind::BoundsCheck), "{src}");
        let o = run(&src.replace("WRITE", write));
        let residual = o.verdicts("f", RtKind::BoundsCheck).into_iter().filter(|v| *v != Verdict::Proven).count();
        assert_eq!(residual, checks, "{src}");
    }
}

/// The type of a place read through a raw pointer says nothing about the storage it lies in (a cast may have
/// changed the pointer's target type, and the pointer still reaches the value it was taken of): a length read
/// through one ends at every direct write to storage that links may point to, and at every call that writes
/// through its links, whatever the types written. A write to a variable no link points to, and a call that writes
/// nothing of its callers, keep it.
#[test]
fn lengths_behind_raw_pointers_end_at_writes_of_any_type() {
    let types = "struct A([[u64]] m)\nstruct B([[i64]] m)\nu0 reset(&mut A a) { *a = A(new [new [7u64]]) }\n\
                 u0 keep(&mut A a) { }\n";
    let direct = "i64 f(usize i, usize j, mut u64 n) { mut s := A(new [new [1u64, 2, 3]])\n \
                  rp := (&mut s as #mut A) as #mut B\n \
                  unsafe { if i < (*rp).m.len { if j < (*rp).m[i].len { WRITE\n return (*rp).m[i][j] } } }\n 0 }";
    let call = "i64 f(#mut B rp, &mut A a, usize i, usize j) { \
                unsafe { if i < (*rp).m.len { if j < (*rp).m[i].len { WRITE\n return (*rp).m[i][j] } } }\n 0 }";
    for (src, kept, write) in [(direct, "n = 7", "s = A(new [new [7u64]])"), (call, "keep(a)", "reset(a)")] {
        let src = format!("{types}{src}\nu8 main() {{ 0 }}");
        assert!(run(&src.replace("WRITE", kept)).all_proven("f", RtKind::BoundsCheck), "{src}");
        let o = run(&src.replace("WRITE", write));
        let residual = o.verdicts("f", RtKind::BoundsCheck).into_iter().filter(|v| *v != Verdict::Proven).count();
        assert_eq!(residual, 2, "{src}");
    }
}

/// A slice of a growable array in a local (`sl := v[..]`) points into the elements that the local names as its own
/// parts (`v[i]`): a write through the slice, in the function or in a callee given the slice, ends what is known
/// about the elements, and a write to an element ends what is known about the places read through the slice.
/// Without the write, each index is proven.
#[test]
fn slices_of_growable_arrays_alias_the_elements_of_the_local() {
    let zap = "u0 zap([]mut [u64] s) { s[0] = new [7u64] }\nu0 look([]mut [u64] s) { }\n";
    let through_slice = "u64 f(usize i, usize j) { mut v := new [new [1u64, 2, 3], new [1u64]]\n \
                         []mut [u64] sl = v[..]\n if i < v.len { if j < v[i].len { WRITE\n return v[i][j] } }\n 0 }";
    let to_element = "u64 f(usize i, usize j) { mut v := new [new [1u64, 2, 3], new [1u64]]\n \
                      []mut [u64] sl = v[..]\n if i < sl.len { if j < sl[i].len { WRITE\n return sl[i][j] } }\n 0 }";
    let values = "u64 f(usize i) { mut v := new [3usize, 1]\n w := new [1u64, 2, 3, 4]\n []mut usize sl = v[..]\n \
                  if i < v.len { if v[i] < w.len { WRITE\n return w[v[i]] } }\n 0 }";
    let in_callee = "u64 f(usize i, usize j) { mut v := new [new [1u64, 2, 3], new [1u64]]\n \
                     if i < v.len { if j < v[i].len { WRITE\n return v[i][j] } }\n 0 }";
    let cases = [
        (through_slice, "discard sl.len", "sl[0] = new [7u64]"),
        (through_slice, "look(sl)", "zap(sl)"),
        (to_element, "discard v.len", "v[0] = new [7u64]"),
        (values, "discard sl.len", "sl[0] = 100"),
        (in_callee, "look(v[..])", "zap(v[..])"),
    ];
    for (src, kept, write) in cases {
        let src = format!("{zap}{src}\nu8 main() {{ 0 }}");
        assert!(run(&src.replace("WRITE", kept)).all_proven("f", RtKind::BoundsCheck), "{src}\n{kept}");
        let o = run(&src.replace("WRITE", write));
        assert!(!o.all_proven("f", RtKind::BoundsCheck), "{src}\n{write}");
    }
}

/// A fact about an index read from an element of a growable array behind a link ends at a call that replaces a
/// value holding that array: the struct around it (`*w = W(..)`) or an array of arrays (`*m = new [..]`). The
/// elements are not stored inline in the array's handle, so the types the call writes overlap the handle, not the
/// element (`writes`); a call that writes neither keeps the fact.
#[test]
fn index_facts_from_array_elements_end_at_calls_replacing_the_array() {
    let in_struct = "struct W([usize] idx)\nstruct S(W w, [u64] v)\n\
                     u0 reset(&mut W w) { *w = W(new [100 as usize]) }\nu0 keep(&mut W w) { }\n\
                     u64 f(&mut S s, usize i) { if i < s.w.idx.len { if s.w.idx[i] < s.v.len { CALL(&mut s.w)\n \
                     return s.v[s.w.idx[i]] } }\n 0 }\nu8 main() { 0 }";
    let nested = "struct S([[usize]] m, [u64] v)\n\
                  u0 reset(&mut [[usize]] m) { *m = new [new [100 as usize]] }\nu0 keep(&mut [[usize]] m) { }\n\
                  u64 f(&mut S s, usize i) { if i < s.m.len && i < s.m[i].len { if s.m[i][i] < s.v.len { \
                  CALL(&mut s.m)\n return s.v[s.m[i][i]] } }\n 0 }\nu8 main() { 0 }";
    // (after `reset`, the index into `s.v` is checked, and so are the indices into the replaced arrays)
    for (src, checks) in [(in_struct, 2), (nested, 3)] {
        assert!(run(&src.replace("CALL", "keep")).all_proven("f", RtKind::BoundsCheck), "{src}");
        let o = run(&src.replace("CALL", "reset"));
        let residual = o.verdicts("f", RtKind::BoundsCheck).into_iter().filter(|v| *v != Verdict::Proven).count();
        assert_eq!(residual, checks, "{src}");
    }
}

/// Replacing an array through a link replaces the arrays inside its elements too, and so does a `pop` (a later push
/// puts another element where the last one was): the length summary names every array type the replaced value
/// contains, so no length of a caller's nested array survives the call (`writes`).
#[test]
fn replacing_an_array_replaces_the_arrays_in_its_elements() {
    let src = "struct Cell(u8 v)\nstruct Row([Cell] cells)\nstruct T([Row] rows)\n\
               u0 replace(&mut T t) { t.rows = new [Row] }\nu0 shrink(&mut [Row] rows) { discard rows.pop() }\n\
               u0 grow(&mut [Row] rows) { rows.push(Row(new [Cell])) }\nu8 main() { 0 }";
    let o = run(src);
    let tcx = TyCx::new(&o.program, &o.typed);
    let rel = TypeRel::new(&tcx);
    let summaries = super::super::writes::summaries(&rel, &o.mir.bodies);
    // the element types of the array types a function may resize or replace
    let resized = |f: &str| -> Vec<String> {
        let summary = summaries[&o.def(f)].clone().expect("a known summary");
        let elem = |t: &TyId| match rel.kind(*t) {
            TyKind::Buffer(e) => tcx.ty_str(*e),
            _ => panic!("not an array"),
        };
        let mut out: Vec<String> = summary.types.iter().map(elem).collect();
        out.sort();
        out
    };
    assert_eq!(resized("replace"), ["Cell", "Row"]);
    assert_eq!(resized("shrink"), ["Cell", "Row"]);
    assert_eq!(resized("grow"), ["Row"], "a push keeps the elements there are");
}

/// A signed counter that starts at a non-negative constant and only counts up stays non-negative; compared with the
/// length converted to its type, it proves the check of the counter converted back (`bounds::signed`). A cast never
/// makes a non-negative value larger, so this holds even where `a.len as i32` wraps.
#[test]
fn signed_counters_below_a_converted_length() {
    let proven = [
        "while i < a.len as i32 { s += a[i as usize]\n i += 1 }",
        "n := a.len as i64\n while i < n { s += a[i as usize]\n i += 1 }",
        "n := a.len as i8\n while i < n { s += a[i as usize]\n i += 2 }",
        "while i < a.len as i32 { s += a[(i as u8) as usize]\n i += 1 }",
        "while i < a.len as i32 { if i >= 0 { s += a[i as usize] }\n i -= 1 }",
    ];
    // a counter that may be negative (`-1 as usize` is the largest `usize`), one that counts down, a narrowing cast
    // of the counter that may turn negative, a comparison with a negative constant
    let residual = [
        "i = -1\n while i < a.len as i32 { s += a[i as usize]\n i += 1 }",
        "while i < a.len as i32 { s += a[i as usize]\n i -= 1 }",
        "while i < a.len as i32 { s += a[(i as i8) as usize]\n i += 1 }",
        "i = p\n if i > -5 && i < a.len as i32 { s += a[i as usize] }",
    ];
    let program = |body: &str| {
        format!("i64 f([]i64 a, i32 p) {{ mut s := 0 as i64\n mut i := 0 as i32\n {body}\n s }}\nu8 main() {{ 0 }}")
    };
    for body in proven {
        assert!(run(&program(body)).all_proven("f", RtKind::BoundsCheck), "{body}");
    }
    for body in residual {
        assert_eq!(run(&program(body)).reasons("f", RtKind::BoundsCheck), vec![ReasonKind::DynamicIndex], "{body}");
    }
}

/// The function `f` of the method body `body` of a struct with a slice field `s` and an index field `at` (`P`), or
/// with a growable array field (`V`).
fn field_method(ty: &str, body: &str) -> Out {
    // (`any` may write a `usize` in storage that links reach: its write summary ends the facts about `at`)
    let decls =
        "struct P([]char s, usize at)\nstruct V([char] s, usize at)\n@tls mut usize Z = 0\nu0 any() { Z = 1 }\n";
    run(&format!("{decls}impl {ty} {{ {body} }}\nu8 main() {{ 0 }}"))
}

/// A field read straight from its place keeps what is known about it while the place keeps its value: the guard
/// `this.at <= this.s.len` proves the slice `this.s[this.at..]`, of a slice field and of a growable array field, and
/// the index of an element read from a field.
#[test]
fn bounds_of_fields_read_through_a_link() {
    let suffix = "[]char .f() { if this.at <= this.s.len { return this.s[this.at..] }\n this.s[..] }";
    assert!(slices_unchecked(&field_method("P", suffix), "f"));
    assert!(slices_unchecked(&field_method("V", suffix), "f"));
    // a copy of the field into a local is the same value
    let copied = "[]char .f() { at := this.at\n if at <= this.s.len { return this.s[this.at..] }\n this.s }";
    assert!(slices_unchecked(&field_method("P", copied), "f"));
    let element = "char .f() { if this.at < this.s.len { return this.s[this.at] }\n 'x' }";
    assert!(field_method("P", element).all_proven("f", RtKind::BoundsCheck));
}

/// What is known about a field ends where it may change: a write to it, a call that may write it, a write through
/// another link, or a `pop` and `push` of the array its element lies in.
#[test]
fn bounds_of_fields_that_may_change_stay() {
    let guarded = |between: &str| {
        let slice = format!("if this.at <= this.s.len {{ {between}\n return this.s[this.at..] }}");
        format!("[]char mut.f(&mut usize r) {{ {slice}\n this.s }}")
    };
    // (proven with nothing in between, also in a `mut` method)
    assert!(slices_unchecked(&field_method("P", &guarded("")), "f"));
    for between in ["this.at = 100", "any()", "*r = 100"] {
        assert!(!slices_unchecked(&field_method("P", &guarded(between)), "f"), "{between}");
    }
    let popped = "[]char f([]char s, &mut [usize] v) { if v[0] <= s.len { discard v.pop()\n v.push(100)\n \
                  return s[v[0]..] }\n s }\nu8 main() { 0 }";
    assert!(!slices_unchecked(&run(popped), "f"));
}

/// At a loop head, what is known about a field before the loop stays only if the body keeps it: a guard before a
/// loop that does not touch the field proves the slice inside the loop, a loop that writes the field or calls a
/// function leaves the slice after it checked.
#[test]
fn bounds_of_fields_across_loops() {
    let inside = "[]char .f() { if this.at <= this.s.len { mut n := 0usize\n mut t := this.s[..]\n \
                  while n < 3 { t = this.s[this.at..]\n n += 1 }\n return t }\n this.s[..] }";
    assert!(slices_unchecked(&field_method("P", inside), "f"));
    assert!(slices_unchecked(&field_method("V", inside), "f"));
    let after = |body: &str| {
        format!(
            "[]char mut.f() {{ if this.at <= this.s.len {{ mut n := 0usize\n while n < 3 {{ {body}\n n += 1 }}\n \
             return this.s[this.at..] }}\n this.s }}"
        )
    };
    assert!(slices_unchecked(&field_method("P", &after("")), "f"));
    for body in ["this.at = 100", "this.at += 1", "any()"] {
        assert!(!slices_unchecked(&field_method("P", &after(body)), "f"), "{body}");
    }
}

/// A value computed from an element indexed by `i` is not a bound of the element indexed by the new value of `i`.
#[test]
fn bounds_of_elements_indexed_by_an_assigned_local_stay() {
    let program = |update: &str| {
        format!(
            "[]char f([]char s, []usize v, usize k) {{ mut i := k\n if i < v.len && v[i] < i {{ {update}\n \
             if i <= s.len && i < v.len {{ return s[v[i]..] }} }}\n s }}\nu8 main() {{ 0 }}"
        )
    };
    for update in ["i = v[i] + 1", "i = i + 1", "i = i + 0"] {
        assert!(!slices_unchecked(&run(&program(update)), "f"), "{update}");
    }
}

/// On the `false` edge of `a || b` both operands are `false`: the facts of the right operand's path become
/// implications of the operator's value at the join of its two paths (also in a loop, where that join is reached
/// again). The `true` edge, a reassigned index and an index written through a `mut` link learn nothing.
#[test]
fn facts_of_both_parts_of_a_disjunction_hold_on_its_false_edge() {
    let both = "i64 f([]i64 a, []i64 b, usize i, usize j) { if i >= a.len || j >= b.len { return 0 }\n a[i] + b[j] }";
    assert!(run(&format!("{both}\nu8 main() {{ 0 }}")).all_proven("f", RtKind::BoundsCheck));
    let negated = "i64 f([]i64 a, usize i, usize n) { if !(i < n && n <= a.len) { return 0 }\n a[i] }";
    assert!(run(&format!("{negated}\nu8 main() {{ 0 }}")).all_proven("f", RtKind::BoundsCheck));
    let looped = "i64 f([]i64 a, usize i) { mut s := 0 as i64\n mut x := i\n \
                  while !(x >= a.len || s > 100) { s = s + a[x]\n x += 1 }\n s }";
    assert!(run(&format!("{looped}\nu8 main() {{ 0 }}")).all_proven("f", RtKind::BoundsCheck));
    // a call as the other operand: its path reaches the join of the operator last
    for called in ["if i >= a.len || any() { return 0 }\n a[i]", "if !(i < a.len && any()) { return 0 }\n a[i]"] {
        let src = format!("u1 any() {{ true }}\ni64 f([]i64 a, usize i) {{ {called} }}\nu8 main() {{ 0 }}");
        assert!(run(&src).all_proven("f", RtKind::BoundsCheck), "{called}");
    }
    let stays = |body: &str| {
        let src = format!(
            "u0 bump(&mut usize p) {{ *p = 1000 }}\nu1 any() {{ true }}\n\
             i64 f([]i64 a, []i64 b, usize i, usize j) {{ mut k := i\n {body} }}\nu8 main() {{ 0 }}"
        );
        assert_eq!(run(&src).reasons("f", RtKind::BoundsCheck), vec![ReasonKind::DynamicIndex], "{body}");
    };
    stays("if k >= a.len || j >= b.len { return a[k] }\n 0");
    stays("if k < a.len || j < b.len { return a[k] }\n 0");
    stays("if k < a.len || any() { return a[k] }\n 0");
    stays("if k >= a.len || j >= b.len { return 0 }\n k = k + 1\n a[k]");
    stays("if k >= a.len || j >= b.len { return 0 }\n bump(&mut k)\n a[k]");
}

/// `x == y` orders its operands both ways, `x != y` strictly where `x <= y` is known (and an unsigned value is at
/// least 0); a disequality alone gives no order.
#[test]
fn equalities_and_disequalities_order_their_operands() {
    for body in [
        "if a.len == 0 { return 0 }\n a[a.len - 1] + a[0]",
        "if a.len != 0 { a[0] } else { 0 }",
        "if n > a.len { return 0 }\n if n == a.len { return 0 }\n a[n]",
        "if n <= a.len && n != a.len { a[n] } else { 0 }",
        "if n < a.len { if m == n { return a[m] } }\n 0",
        "if n > a.len || n == 0 { return 0 }\n a[n - 1]",
    ] {
        let src = format!("i64 f([]i64 a, usize n, usize m) {{ {body} }}\nu8 main() {{ 0 }}");
        assert!(run(&src).all_proven("f", RtKind::BoundsCheck), "{body}");
    }
    let constant = "i64 f([i64; 8] a, usize x) { if x == 5 { a[x] } else { 0 } }\nu8 main() { 0 }";
    assert!(run(constant).all_proven("f", RtKind::BoundsCheck));
    for body in [
        "if n != a.len { a[n] } else { 0 }",
        "if n == m || n >= a.len { return 0 }\n a[m]",
        "if n == 0 { return a[n] }\n 0",
    ] {
        let src = format!("i64 f([]i64 a, usize n, usize m) {{ {body} }}\nu8 main() {{ 0 }}");
        assert_eq!(run(&src).reasons("f", RtKind::BoundsCheck), vec![ReasonKind::DynamicIndex], "{body}");
    }
    let near = "i64 f([i64; 6] a, usize x) { if x != 5 { a[x] } else { 0 } }\nu8 main() { 0 }";
    assert_eq!(run(near).reasons("f", RtKind::BoundsCheck), vec![ReasonKind::DynamicIndex]);
}

/// Places whose index locals are equal are the same place: the length of `v[b]` read by the loop bound is the
/// length of `v[b]` at the access, although every access copies `b` into a temporary of its own.
#[test]
fn bounds_places_with_equal_indices_are_the_same() {
    let src = |inner: &str| {
        format!(
            "i64 f(&[[i64]] v, usize b, usize c) {{ if b >= v.len || c >= v.len {{ return 0 }}\n mut i64 s = 0\n \
             for i in 0..v[b].len {{ s += v[{inner}][i] }}\n s }}\nu8 main() {{ 0 }}"
        )
    };
    assert!(run(&src("b")).all_proven("f", RtKind::BoundsCheck));
    assert_eq!(run(&src("c")).reasons("f", RtKind::BoundsCheck), vec![ReasonKind::DynamicIndex]);
}

/// A computation of the same integer arithmetic on the same values is the same value: the bound of the loop of
/// pushes (`0..(n * n)`) is the bound of a later loop over the array, computed again.
#[test]
fn bounds_recomputed_arithmetic_is_the_same_value() {
    let push_then_read = |between: &str| {
        format!(
            "i64 f(usize m) {{ mut n := m\n mut c := new [i64]\n for _ in 0..(n * n) {{ c.push(0) }}\n {between}\n \
             mut i64 s = 0\n for i in 0..(n * n) {{ s += c[i] }}\n s }}\nu8 main() {{ 0 }}"
        )
    };
    assert!(run(&push_then_read("")).all_proven("f", RtKind::BoundsCheck));
    // `n` changes in between: the second product is another value
    let changed = push_then_read("n += 1");
    assert_eq!(run(&changed).reasons("f", RtKind::BoundsCheck), vec![ReasonKind::DynamicIndex]);
    // the update `child += 1` of the operand of the tested `child + 1` makes `child` that value
    let update = |step: &str| {
        format!(
            "i64 f([]i64 a, usize c, usize end: end <= a.len) {{ mut child := c\n \
             if child + 1 < end {{ child += {step}\n return a[child] }}\n 0 }}\nu8 main() {{ 0 }}"
        )
    };
    assert!(run(&update("1")).all_proven("f", RtKind::BoundsCheck));
    assert_eq!(run(&update("2")).reasons("f", RtKind::BoundsCheck), vec![ReasonKind::DynamicIndex]);
}

/// A read of an immutable global with a constant initializer is that constant (also in arithmetic of constants:
/// `N / 2`); a mutable one is not.
#[test]
fn bounds_constant_globals_are_constants() {
    let src = |global: &str, between: &str| {
        format!(
            "{global}\nu0 g() {{ }}\ni64 f() {{ mut c := new [i64]\n for _ in 0..N {{ c.push(0) }}\n {between}\n \
             c[N / 2] }}\nu8 main() {{ 0 }}"
        )
    };
    assert!(run(&src("usize N = 10", "g()")).all_proven("f", RtKind::BoundsCheck));
    let changed = src("@tls mut usize N = 10", "N = 100");
    assert_eq!(run(&changed).reasons("f", RtKind::BoundsCheck), vec![ReasonKind::DynamicIndex]);
}

/// The product rule also excludes the overflow of what it bounds: `i * n` and `i * n + j` are at most `n * n`, which
/// was computed (checked) before, so only that product keeps its overflow check.
#[test]
fn products_below_a_computed_product_cannot_overflow() {
    let src = |rows: &str| {
        format!(
            "u0 f(usize n) {{ mut c := new [i64]\n for _ in 0..(n * n) {{ c.push(0) }}\n \
             for i in 0..{rows} {{ for j in 0..n {{ c[i * n + j] = 1 }} }}\n}}\nu8 main() {{ 0 }}"
        )
    };
    let checked = |o: &Out| -> Vec<BinOp> {
        let statements = o.mir.bodies[&o.def("f")].blocks.iter().flat_map(|bb| &bb.statements);
        let ops = statements.filter_map(|st| match &st.kind {
            StatementKind::Assign(_, Rvalue::Binary(op @ (BinOp::Add | BinOp::Mul), ..)) => Some(*op),
            _ => None,
        });
        ops.collect()
    };
    assert_eq!(checked(&run(&src("n"))), vec![BinOp::Mul]);
    // a row past the last: `i * n` may exceed `n * n`
    assert_eq!(checked(&run(&src("(n + 1)"))).iter().filter(|op| **op == BinOp::Mul).count(), 2);
}

/// A row-major index `i * n + j` with `i < n` and `j < n` is below the product `n * n` (the length of the array of
/// `n * n` elements); a row or a column past the last stays checked.
#[test]
fn bounds_row_major_index_below_product() {
    let src = |rows: &str, cols: &str, index: &str| {
        format!(
            "i64 f(usize n) {{ mut c := new [i64]\n for _ in 0..(n * n) {{ c.push(0) }}\n mut i64 s = 0\n \
             for i in 0..{rows} {{ for j in 0..{cols} {{ s += c[{index}] }} }}\n s }}\nu8 main() {{ 0 }}"
        )
    };
    for index in ["i * n + j", "j + n * i", "i * n", "i * n + i"] {
        assert!(run(&src("n", "n", index)).all_proven("f", RtKind::BoundsCheck), "{index}");
    }
    let past_the_end = [("(n + 1)", "n", "i * n + j"), ("n", "(n + 1)", "i * n + j"), ("n", "n", "i * (n + 1)")];
    for (rows, cols, index) in past_the_end {
        let o = run(&src(rows, cols, index));
        assert_eq!(o.reasons("f", RtKind::BoundsCheck), vec![ReasonKind::DynamicIndex], "{rows} {cols} {index}");
    }
}

/// The order of the constants relates a constant only to the larger constants, not to the values of places that the
/// order of the variants puts after them: `*l == *r` of two links says nothing about `2 <= *r`, and `*r -= 2` keeps
/// its overflow check; `2 <= *r` tested before removes it.
#[test]
fn constants_are_not_below_the_values_of_places() {
    let src = |test: &str| {
        format!(
            "&mut usize idm(&mut usize p) {{ p }}\nusize f(usize a, mut usize b) {{ l := &b\n r := idm(&mut b)\n \
             if {test} {{ *r -= 2\n if *l < b {{ return 1 }}\n return a }}\n a }}\nu8 main() {{ 0 }}"
        )
    };
    let subtractions = |o: &Out| -> Vec<bool> {
        let statements = o.mir.bodies[&o.def("f")].blocks.iter().flat_map(|bb| &bb.statements);
        let subs = statements.filter_map(|st| match &st.kind {
            StatementKind::Assign(_, Rvalue::Binary(BinOp::Sub, ..)) => Some(true),
            StatementKind::Assign(_, Rvalue::UncheckedBinary(BinOp::Sub, ..)) => Some(false),
            _ => None,
        });
        subs.collect()
    };
    assert_eq!(subtractions(&run(&src("*l == *r"))), vec![true]);
    assert_eq!(subtractions(&run(&src("2 <= *r"))), vec![false]);
}

/// The value read before a write may be changed by the write itself: after `l = *p + 1` with `p` linking to `l`, `*p` is
/// the new `l`, not a value below it.
#[test]
fn an_assignment_to_a_linked_local_gives_no_fact_about_the_link_target() {
    let kept = |body: &str| {
        let src = format!("struct S(&mut usize at)\nu8 f([]u8 a, usize k) {{ mut l := k\n p := &mut l\n {body}\n 0 }}\nu8 main() {{ 0 }}");
        run(&src).reasons("f", RtKind::BoundsCheck).len()
    };
    assert_eq!(kept("l = *p + 1\n if l <= a.len { r := a[*p]\n *p = 0\n return r }"), 1);
    assert_eq!(kept("l = *p - 1\n if *p <= a.len { r := a[l]\n *p = 0\n return r }"), 1);
    // (in bounds, since `*p` is `l` after the write; but `l <= *p` was computed from the old `*p` and is no reason)
    assert_eq!(kept("l = *p / 2\n if *p < a.len { r := a[l]\n *p = 0\n return r }"), 1);
    assert_eq!(kept("l = *p + 1\n e := *p + 1\n if l <= a.len { r := a[e - 1]\n *p = 0\n return r }"), 1);
    // the link in a struct, in a loop, and in a compound assignment
    assert_eq!(kept("s := S(p)\n l = *s.at + 1\n if l <= a.len { r := a[*s.at]\n *s.at = 0\n return r }"), 1);
    assert_eq!(kept("mut h := 0u8\n for q in 0..2 { l = *p + 1\n if l <= a.len { h = a[*p] } }\n *p = 0\n return h"), 1);
    // the write does not change `i`, so `i < l` holds after it
    assert_eq!(kept("i := *p\n l = i + 1\n if l <= a.len { r := a[i]\n *p = 0\n return r }"), 0);
}

/// The difference and the sum must not overwrite `lo` or `hi`: after `hi = hi - lo`, `lo + hi / 2` may lie above `hi`.
#[test]
fn a_midpoint_needs_its_ends_after_the_first_statement() {
    let kept = |first: &str, mid: &str, tested: &str| {
        let src = format!(
            "u8 f([]u8 a, usize i, usize j) {{ mut lo := i\n mut hi := j\n if lo > hi {{ return 0 }}\n {first}\n \
             mid := {mid}\n if {tested} < a.len {{ return a[mid] }}\n 0 }}\nu8 main() {{ 0 }}"
        );
        run(&src).reasons("f", RtKind::BoundsCheck).len()
    };
    assert_eq!(kept("t := hi - lo", "lo + t / 2", "hi"), 0);
    assert_eq!(kept("hi = hi - lo", "lo + hi / 2", "hi"), 1);
    assert_eq!(kept("hi -= lo", "lo + hi / 2", "hi"), 1);
    assert_eq!(kept("lo = hi - lo", "lo + lo / 2", "hi"), 1);
    assert_eq!(kept("s := lo + hi", "s / 2", "hi"), 0);
    // `lo <= mid` does not hold for the average with the new `hi`: the subtraction keeps its check
    let o = run("usize f(usize lo, usize j) { mut hi := j\n hi = lo + hi\n mid := hi / 2\n mid - lo }\nu8 main() { 0 }");
    assert!(o.checked("f").contains(&BinOp::Sub));
}

/// The statement `mid = lo + h` computes a midpoint only where `h` is half of the distance: the same statement after
/// `h = j` computes none, in the same block and in another branch.
#[test]
fn a_midpoint_is_no_property_of_the_text_of_its_statement() {
    let kept = |halved: &str, other: &str| {
        let src = format!(
            "u8 f([]u8 a, usize j, u1 b) {{ lo := 0usize\n hi := a.len\n mut h := 0usize\n mut s := 0usize\n mut mid := 0usize\n \
             if lo > hi {{ return 0 }}\n if b {{ {halved} }} else {{ {other} }}\n \
             if mid >= 1 {{ return a[mid - 1] }}\n 0 }}\nu8 main() {{ 0 }}"
        );
        run(&src).reasons("f", RtKind::BoundsCheck).len()
    };
    let half = "t := hi - lo\n h = t / 2\n mid = lo + h";
    assert_eq!(kept(half, half), 0);
    assert_eq!(kept(half, "h = j\n mid = lo + h"), 1);
    assert_eq!(kept(&format!("{half}\n h = j\n mid = lo + h"), half), 1);
    let average = "s = lo + hi\n mid = s / 2";
    assert_eq!(kept(average, average), 0);
    assert_eq!(kept(average, "s = j\n mid = s / 2"), 1);
}

/// A midpoint is none if one of the values it is computed from changes in between through a link.
#[test]
fn a_midpoint_ends_at_a_write_through_a_link() {
    let kept = |linked: &str, write: &str| {
        let src = format!(
            "u8 f([]u8 a, usize j) {{ mut lo := 0usize\n mut hi := a.len\n mut t := 0usize\n mut h := 0usize\n \
             p := &mut {linked}\n t = hi - lo\n h = t / 2\n {write}\n mid := lo + h\n \
             if mid >= 1 {{ r := a[mid - 1]\n *p = 0\n return r }}\n 0 }}\nu8 main() {{ 0 }}"
        );
        run(&src).reasons("f", RtKind::BoundsCheck).len()
    };
    for linked in ["lo", "h"] {
        assert_eq!(kept(linked, "*p = j"), 1, "{linked}");
    }
}
