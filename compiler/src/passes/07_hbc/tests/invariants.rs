//! Loop invariants of the bounds analysis: order facts that hold when a loop is entered and that its body
//! re-establishes are kept at the loop head.

use super::*;

/// Whether every bounds check of `f` in `src` (followed by an empty `main`) is proven.
fn proven(src: &str, f: &str) -> bool {
    run(&format!("{src}\nu8 main() {{ 0 }}")).all_proven(f, RtKind::BoundsCheck)
}

/// The number of bounds checks of `f` in `src` that stay.
fn residual(src: &str, f: &str) -> usize {
    run(&format!("{src}\nu8 main() {{ 0 }}")).reasons(f, RtKind::BoundsCheck).len()
}

/// `j <= i` holds at the entry (`j = i`) and is kept by `j -= 1`: with `i < hi <= a.len`, every access is proven.
#[test]
fn an_index_counted_down_from_another_stays_below_it() {
    let insertion = "u0 insertion([]mut i64 a, usize lo, usize hi: hi <= a.len) { mut i := lo + 1\n \
                     while i < hi { x := a[i]\n mut j := i\n \
                     while j > lo && a[j - 1] > x { a[j] = a[j - 1]\n j -= 1 }\n a[j] = x\n i += 1 } }";
    assert!(proven(insertion, "insertion"));
}

/// A counter that starts at the length and counts down stays at most the length; the element below it exists.
#[test]
fn a_countdown_from_the_length_stays_in_bounds() {
    let reversed = "i64 f([]i64 a) { mut i64 s = 0\n n := a.len\n mut j := n\n while j > 0 { j -= 1\n s += a[j] }\n s }";
    assert!(proven(reversed, "f"));
    let heapsort = "u0 f([]mut i64 a) { n := a.len\n mut e := n\n \
                    while e > 1 { e -= 1\n t := a[0]\n a[0] = a[e]\n a[e] = t } }";
    assert!(proven(heapsort, "f"));
}

/// Two indices that move towards each other: the upper one only decreases, the lower one stays below it.
#[test]
fn indices_moving_towards_each_other_stay_in_bounds() {
    let reverse = "u0 f([]mut u8 w) { if w.len < 2 { return }\n mut i := 0usize\n mut j := w.len - 1\n \
                   while i < j { t := w[i]\n w[i] = w[j]\n w[j] = t\n i += 1\n j -= 1 } }";
    assert!(proven(reverse, "f"));
}

/// `1 <= i` is an invariant of a loop that counts up from 1, so `i - 1` is an index below `i`.
#[test]
fn a_counter_stays_at_least_its_start() {
    let pairs = "i64 f([]i64 a) { mut i64 s = 0\n mut i := 1usize\n \
                 while i < a.len { s += a[i] - a[i - 1]\n i += 1 }\n s }";
    assert!(proven(pairs, "f"));
}

/// The sift-up loop of a binary heap: `i < len` is kept by `i = (i - 1) / 2`.
#[test]
fn a_heap_parent_stays_in_bounds() {
    let sift_up = "u0 f([]mut i64 a) { if a.len == 0 { return }\n mut i := a.len - 1\n \
                   while i > 0 { p := (i - 1) / 2\n if a[p] <= a[i] { break }\n \
                   t := a[p]\n a[p] = a[i]\n a[i] = t\n i = p } }";
    assert!(proven(sift_up, "f"));
}

/// A value chosen by a branch is below what both choices are below.
#[test]
fn a_value_from_two_branches_keeps_their_common_bound() {
    let clamp = "u32 f([u32; 32] hist, usize l) { k := if l < 31 { l } else { 31 }\n hist[k] }";
    assert!(proven(clamp, "f"));
    let either = "i64 f([]i64 a, usize i, usize j, u1 c) { if i >= a.len { return 0 }\n \
                  if j >= a.len { return 0 }\n mut m := i\n if c { m = j }\n a[m] }";
    assert!(proven(either, "f"));
}

/// A candidate that the body breaks on one path is not an invariant.
#[test]
fn an_invariant_broken_on_one_path_is_dropped() {
    let grows = "i64 f([]i64 a, usize i, u1 c) { if i >= a.len { return 0 }\n mut j := i\n mut i64 s = 0\n \
                 while j > 0 { if c { j += 2 } else { j -= 1 }\n s += a[j] }\n s }";
    assert_eq!(residual(grows, "f"), 1);
    // the same loop without the growing path is proven
    let shrinks = "i64 f([]i64 a, usize i, u1 c) { if i >= a.len { return 0 }\n mut j := i\n mut i64 s = 0\n \
                   while j > 0 { j -= 1\n s += a[j] }\n s }";
    assert!(proven(shrinks, "f"));
}

/// A step of two does not keep `i <= n` (only a step of one turns `i < n` into `i + 1 <= n`).
#[test]
fn a_step_of_two_may_pass_the_bound() {
    let by = |step: usize| {
        format!(
            "i64 f([]i64 a) {{ n := a.len\n mut i := 0usize\n while i < n {{ i += {step} }}\n \
             if i > 0 {{ return a[i - 1] }}\n 0 }}"
        )
    };
    assert!(proven(&by(1), "f"));
    assert_eq!(residual(&by(2), "f"), 1);
}

/// The invariant is relative to the length: a body that shrinks the array ends it.
#[test]
fn a_loop_that_shrinks_the_array_keeps_no_bound() {
    let pops = "i64 f(&mut [i64] v) { mut i64 s = 0\n n := v.len\n mut j := n\n \
                while j > 0 { j -= 1\n s += v[j]\n discard v.pop() }\n s }";
    assert_eq!(residual(pops, "f"), 1);
}

/// A value assigned from a call or from data is not related to the old one.
#[test]
fn an_index_from_a_call_keeps_no_bound() {
    let src = "usize next(usize j) { j * 7 }\n\
               i64 f([]i64 a, usize i) { if i >= a.len { return 0 }\n mut j := i\n mut i64 s = 0\n \
               while j > 0 { j = next(j)\n s += a[j] }\n s }";
    assert_eq!(residual(src, "f"), 1);
}

/// A signed counter that counts down loses `0 <= i`: the converted index may be huge.
#[test]
fn a_signed_countdown_is_not_known_to_stay_non_negative() {
    let src = "i64 f([]i64 a) { mut i64 s = 0\n mut i32 i = 3\n \
               while i > -3 { i -= 1\n if i < a.len as i32 { s += a[i as usize] } }\n s }";
    assert_eq!(residual(src, "f"), 1);
}

/// A check proven in the first round of a loop and not in a later one still leaves the fact of the passed check
/// for the accesses after it: the callback may resize the array (one that reaches `f` shrinks arrays of its type),
/// so `i < len` is no invariant and the first read of `h.items[p]` stays, but the second one is subsumed by it.
#[test]
fn a_check_that_stays_subsumes_the_later_ones_in_the_loop() {
    let src = "@copy struct Item(i64 key, i64 v)\nstruct Heap([Item] items)\n@tls mut [Item] spare = new [Item]\n\
               u0 shrink() { discard spare.pop() }\n\
               i64 f(&mut Heap h, fn u0 () cb) { if h.items.len == 0 { return 0 }\n mut i := h.items.len - 1\n \
               mut i64 s = 0\n while i > 0 { p := (i - 1) / 2\n s += h.items[p].key\n s += h.items[p].v\n cb()\n \
               i = p }\n s }\n\
               i64 g(&mut Heap h) { f(h, shrink) }";
    assert_eq!(residual(src, "f"), 1);
}

/// Overwriting an element that holds a link changes no array: the sift-up loop of a heap of links keeps `i < len`.
#[test]
fn a_write_of_links_keeps_the_length_of_its_array() {
    let src = "struct V(i64 d)\n@copy struct Item(i64 key, &mut V v)\nstruct Heap([Item] items)\n\
               u0 f(&mut Heap h) { if h.items.len == 0 { return }\n mut i := h.items.len - 1\n \
               while i > 0 { p := (i - 1) / 2\n if h.items[p].key <= h.items[i].key { break }\n \
               t := h.items[p]\n h.items[p] = h.items[i]\n h.items[i] = t\n i = p } }";
    assert!(proven(src, "f"));
}

/// A place found through a link that is stored in memory may name another array after a link is overwritten
/// through a link; an array found through a link in a local is still the same one.
#[test]
fn a_write_of_a_link_ends_the_lengths_found_through_stored_links() {
    let types = "struct Node([i64] xs)\nstruct Holder([i64] own, &mut Node n)\n";
    let stored = "i64 f(&mut Holder h, &mut Holder g, &mut Node other, usize i) { \
                  if i < h.n.xs.len { g.n = other\n return h.n.xs[i] }\n 0 }";
    assert_eq!(residual(&format!("{types}{stored}"), "f"), 1);
    let local = "i64 f(&mut Holder h, &mut Holder g, &mut Node other, usize i) { \
                 if i < h.own.len { g.n = other\n return h.own[i] }\n 0 }";
    assert!(proven(&format!("{types}{local}"), "f"));
}

/// A counter that starts at the length itself (no other local holds it) stays at most the length while it only
/// moves down, and the values below it stay below the length: reverse iteration and binary search.
#[test]
fn a_bound_by_the_length_needs_no_local_holding_it() {
    let reversed = "i64 f([]i64 a) { mut i64 s = 0\n mut j := a.len\n while j > 0 { j -= 1\n s += a[j] }\n s }";
    assert!(proven(reversed, "f"));
    let search = "usize f([]i64 a, i64 x) { mut lo := 0usize\n mut hi := a.len\n \
                  while lo < hi { mid := lo + (hi - lo) / 2\n if a[mid] < x { lo = mid + 1 } else { hi = mid } }\n lo }";
    assert!(proven(search, "f"));
}

/// The bound by a length ends where the length may shrink or the sequence is another one.
#[test]
fn a_bound_by_a_length_ends_with_the_length() {
    let popped = "i64 f(&mut [i64] v) { mut i64 s = 0\n mut j := v.len\n discard v.pop()\n \
                  while j > 0 { j -= 1\n s += v[j] }\n s }";
    assert_eq!(residual(popped, "f"), 1);
    let replaced = "i64 f([]i64 a0, []i64 b) { mut a := a0\n mut i64 s = 0\n mut j := a.len\n a = b\n \
                    while j > 0 { j -= 1\n s += a[j] }\n s }";
    assert_eq!(residual(replaced, "f"), 1);
    // a counter that moves up from the length is not below it
    let up = "i64 f([]i64 a) { mut j := a.len\n j += 1\n j -= 1\n if j > 0 { return a[j - 1] }\n 0 }";
    assert_eq!(residual(up, "f"), 1);
}
