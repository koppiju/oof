//! Overflow checks: integer ranges.

use super::*;
use crate::datastructures::ir::ast::BinOp::{self, Add, Mul, Sub};
use crate::datastructures::ir::mir::{Rvalue, StatementKind};
use crate::passes::hbc::dataflow::loop_heads;

/// Functions whose results are not known.
const ANY: &str = "u1 any() { true }\nusize pick(usize x) { x }\n";

/// The operations of `f` in `src` (followed by an empty `main`) that keep their overflow check.
fn checked(src: &str) -> Vec<BinOp> {
    run(&format!("{ANY}{src}\nu8 main() {{ 0 }}")).checked("f")
}

/// Whether `f` in `src` has arithmetic and all of it is proven not to overflow.
fn proven(src: &str) -> bool {
    run(&format!("{ANY}{src}\nu8 main() {{ 0 }}")).all_unchecked("f")
}

// ---- fields with values that no store of the program wrote ----

/// The intrinsics build the struct they return: what the program itself stores in its fields says nothing about it.
#[test]
fn fields_of_structs_that_intrinsics_build_have_no_range() {
    let src = |made: &str| {
        format!(
            "use cix.arith::{{Overflowing, add_overflow, sub_overflow, mul_overflow}}\n\
             use cix.atomic::{{Exchange, Ordering, compare_exchange}}\n\
             usize f(&Overflowing[usize] a, &Exchange[usize] b) {{ a.value * 2 + b.previous * 2 }}\n\
             u0 g(usize x, &mut usize p) {{\n discard f(&Overflowing[usize](2, true), &Exchange[usize](2, true))\n\
             {made} }}"
        )
    };
    assert_eq!(checked(&src("")), []);
    for op in ["add", "sub", "mul"] {
        assert_eq!(checked(&src(&format!("r := {op}_overflow(x, 1usize)"))), [Mul, Add], "{op}");
    }
}

/// A struct built by an intrinsic for another type is another struct.
#[test]
fn intrinsics_take_only_the_ranges_of_the_struct_they_build() {
    let src = "use cix.arith::{Overflowing, add_overflow}\n\
               usize f(&Overflowing[usize] a) { a.value * 2 }\n\
               u0 g(u8 x) { discard f(&Overflowing[usize](2, true))\n r := add_overflow(x, 1u8) }";
    assert_eq!(checked(src), []);
}

/// The storage of a global is zero until its initializer has stored the value, and a destructor that runs during the
/// initialization can read it.
#[test]
fn ranges_of_the_fields_of_globals_contain_zero() {
    let src = |global: &str| {
        format!("struct P(usize n)\n{global}\nusize f(&P p) {{ p.n - 1 }}\nu0 g() {{ q := P(3)\n discard f(&q) }}")
    };
    assert_eq!(checked(&src("")), []);
    assert_eq!(checked(&src("P START = P(3)")), [Sub]);
    assert_eq!(checked(&src("[P; 2] START = [P(3), P(4)]")), [Sub]);
}

// ---- proven ----

#[test]
fn ranges_counter_below_a_bound() {
    assert!(proven("u0 f(usize n) { mut i := 0usize\n while i < n { i += 1 } }"));
    assert!(proven("u0 f(u8 n) { mut u8 i = 0\n while n > i { i += 1 } }"));
    assert!(proven("u0 f(i32 n) { for i in 0..n { x := any() } }"));
    assert!(proven("u0 f(i32 n) { for i in 0..=n { x := any() } }"));
    // the bound survives calls and an inner loop
    assert!(proven("u0 f(usize n) { for i in 0..n { for j in 0..n { x := pick(0) } } }"));
}

/// A saturating `+|` or `-|` yields the exact result clamped to the range of its type.
#[test]
fn ranges_of_saturating_arithmetic() {
    assert_eq!(checked("u32 f(u32 x) { if x < 10 { y := x +| 5\n return y * 1000 }\n 0 }"), []);
    assert_eq!(checked("u8 f(u8 x) { if x < 10 { d := 5 -| x\n return d * 50 }\n 0 }"), []);
    // clamped at the ends of the type: 255, -128
    assert_eq!(checked("u8 f(u8 x) { y := x +| 200\n y + 1 }"), [Add]);
    assert_eq!(checked("i8 f(i8 x) { y := x -| 100\n y - 1 }"), [Sub]);
    assert_eq!(checked("i8 f(i8 x) { if x > 0 { y := x -| 100\n return y * 4 }\n 0 }"), [Mul]);
    assert_eq!(checked("i8 f(i8 x) { if x > 90 { y := x -| 100\n return y * 4 }\n 0 }"), []);
}

#[test]
fn ranges_decrement_above_a_bound() {
    assert!(proven("u0 f(usize n) { mut i := 0usize\n mut j := n\n while i < j { i += 1\n j -= 1 } }"));
    assert!(proven("u0 f(usize n) { mut i := n\n while i > 0 { i -= 1 } }"));
    assert!(proven("usize f(usize x) { if x != 0 { return x - 1 }\n 0 }"));
}

#[test]
fn ranges_hash_modulo_a_constant() {
    let hash = "i64 f([]u8 w) { mut i64 h = 7\n for i in 0..w.len { h = (h * 131 + w[i] as i64) % 1000000007 }\n h }";
    assert!(proven(hash));
    // the modulus is an immutable global constant
    assert!(proven(&format!("i64 MOD = 1000000007\n{}", hash.replace("1000000007", "MOD"))));
    // a linear congruential generator in a local
    assert!(proven(
        "u64 f(usize n) { mut u64 s = 7\n for i in 0..n { s = (s * 1103515245 + 12345) % 2147483648 }\n s }"
    ));
    // the remainder of a possibly negative value is negative at worst
    assert!(proven("i64 f(i64 x) { mut i64 h = 0\n for i in 0..10 { h = (h * 17) % 1000 + x % 3 }\n h }"));
}

#[test]
fn ranges_casts_from_narrower_types() {
    assert!(proven("i64 f(u8 a, u8 b) { a as i64 + b as i64 * 1000 }"));
    assert!(proven("u32 f(u16 a, u16 b) { a as u32 * b as u32 }"));
    assert!(proven("i32 f(u1 a, u1 b) { a as i32 - 48 + b as i32 }"));
    assert!(proven("i64 f(i32 a) { a as i64 - 1 }"));
}

#[test]
fn ranges_masks_and_divisions() {
    assert!(proven("u32 f(u32 x) { (x & 255) * 1000 + 1 }"));
    assert!(proven("i64 f(i64 x) { (x & 1023) - 1024 }"));
    assert!(proven("u64 f(u64 x) { x / 2 + x / 3 }"));
}

#[test]
fn ranges_branches_on_comparisons() {
    assert!(proven("i32 f(i32 x) { if x < 100 { if x >= -100 { return x * 2 + 1 } }\n 0 }"));
    assert!(proven("i32 f(i32 x) { if x == 5 { return x + 1 }\n 0 }"));
    assert!(proven("u8 f(u8 x) { if x != 255 { return x + 1 }\n 0 }"));
    assert!(proven("u8 f(u8 x, u8 y) { if x < y { return x + 1 }\n 0 }"));
    // the negation of a comparison holds on the other edge
    assert!(proven("u8 f(u8 x) { if x >= 200 { return 0 }\n x + 55 }"));
}

/// The value of `a && b` is `false` where `b` was not evaluated, so `a` holds where it is `true`.
#[test]
fn ranges_short_circuit_conditions() {
    assert!(proven("u0 f(usize n) { mut i := 0usize\n while i < n && any() { i += 1 } }"));
    assert!(proven("u8 f(u8 x) { if any() && x < 10 { return x + 1 }\n 0 }"));
    // `a || b`: on the false edge both are false
    assert!(proven("u8 f(u8 x) { if x >= 10 || any() { return 0 }\n x + 1 }"));
}

/// Intervals do not relate two unknown values; order facts from branches do.
#[test]
fn ranges_differences_of_ordered_locals() {
    assert!(proven("usize f(usize a, usize b) { if a > b { return a - b }\n 0 }"));
    assert!(proven("usize f(usize a, usize b) { if a < b { return 0 }\n a - b }"));
    assert!(proven("usize f(usize lo, usize hi) { mut n := 0usize\n for i in lo..hi { n = hi - i }\n n }"));
    // the wrong way round, and after one of them changed
    assert_eq!(checked("usize f(usize a, usize b) { if a > b { return b - a }\n 0 }"), vec![Sub]);
    let changed = "usize f(usize a, usize b) { mut x := a\n if x > b { x = pick(0)\n return x - b }\n 0 }";
    assert_eq!(checked(changed), vec![Sub]);
    // signed differences of ordered values still overflow (`MAX - MIN`)
    assert_eq!(checked("i8 f(i8 a, i8 b) { if a > b { return a - b }\n 0 }"), vec![Sub]);
}

#[test]
fn ranges_of_returned_values() {
    let o = run("i64 digit(i64 x) { x % 10 }\n\
                 i64 f(i64 x) { digit(x) * 100 + digit(x + 1) }\n\
                 i64 twice(i64 x) { f(x) * 2 }\nu8 main() { 0 }");
    // `x + 1` is the only operation that may overflow
    assert_eq!(o.checked("f"), vec![Add]);
    // the range of `f` reaches its caller, too
    assert!(o.all_unchecked("twice"));
}

// ---- not proven ----

#[test]
fn ranges_unbounded_values_stay_checked() {
    assert_eq!(checked("i32 f(i32 x) { x + 1 }"), vec![Add]);
    assert_eq!(checked("usize f(usize a, usize b) { a - b }"), vec![Sub]);
    assert_eq!(checked("u8 f(u8 a) { a * 2 }"), vec![Mul]);
    assert_eq!(checked("usize f() { x := pick(0)\n x + 1 }"), vec![Add]);
    // a counter without a bound, also a narrow one
    assert_eq!(checked("usize f() { mut c := 0usize\n while any() { c += 1 }\n c }"), vec![Add]);
    assert_eq!(checked("u8 f() { mut u8 c = 0\n while any() { c += 1 }\n c }"), vec![Add]);
}

/// The bound of a loop condition does not bound steps other than the one it was tested for.
#[test]
fn ranges_widened_values_stay_checked() {
    assert_eq!(checked("u0 f(u64 n) { mut x := 1u64\n while x < n { x *= 2 } }"), vec![Mul]);
    assert_eq!(checked("u0 f(usize n) { mut i := 0usize\n while i < n { i += 2 } }"), vec![Add]);
    assert_eq!(checked("u0 f(usize n) { mut i := 0usize\n while i <= n { i += 1 } }"), vec![Add]);
    // the sum of a bounded number of bounded values is not bounded by the analysis (no trip counts)
    assert_eq!(checked("i64 f([]u8 w) { mut i64 s = 0\n for i in 0..w.len { s += w[i] as i64 }\n s }"), vec![Add]);
}

/// An assignment or a call result ends what is known about a local.
#[test]
fn ranges_end_at_assignments() {
    assert_eq!(checked("u0 f(usize n) { mut i := 0usize\n if i < n { i = pick(0)\n i += 1 } }"), vec![Add]);
    assert_eq!(checked("u8 f(u8 n) { mut u8 x = 1\n if any() { x = n }\n x + 1 }"), vec![Add]);
    // the comparison was about the old value
    assert_eq!(
        checked("u8 f(u8 n) { mut u8 x = 0\n c := x < n\n x = n\n if c { return x + 1 }\n 0 }"),
        vec![Add]
    );
}

/// A local that a `mut` link is taken of may change through the link: nothing is known about it.
#[test]
fn ranges_of_linked_locals_are_unknown() {
    let through_call = "u0 bump(&mut usize p) { *p = 18446744073709551615 }\n\
                        u0 f(usize n) { mut i := 0usize\n if i < n { bump(&mut i)\n i += 1 } }";
    assert_eq!(checked(through_call), vec![Add]);
    let through_write = "u0 f(usize n) { mut i := 0usize\n r := &mut i\n if i < n { *r = n\n i += 1 } }";
    assert_eq!(checked(through_write), vec![Add]);
    let by_destructor = "struct Bumper(&mut u8 p)\nimpl Bumper { @implicit pub u0 drop(Self self) { *self.p = 255 } }\n\
                         u0 f() { mut u8 i = 0\n if i < 10 { { b := Bumper(&mut i) }\n i += 1 } }";
    assert_eq!(checked(by_destructor), vec![Add]);
}

/// A shared link cannot write its target: the range of a local survives a call it is passed to by a shared link.
#[test]
fn ranges_of_locals_behind_shared_links_are_kept() {
    let src = "usize peek(&usize p) { *p }\nu0 f(usize n) { mut i := 0usize\n if i < n { discard peek(&i)\n i += 1 } }";
    assert_eq!(checked(src), Vec::new());
}

/// A field below another value of its type is incremented without a check also where the sum is stored straight
/// back into the field (`s.at += 1`), through a `mut` link or in a local struct, after a test or from a precondition;
/// a write, a call that may write a `usize` or a write through another link between the bound and the increment may
/// change the field.
#[test]
fn ranges_increments_of_fields_below_a_bound() {
    let s = "struct S([u8] v, usize at, usize limit)\nu0 g(&mut S s) { s.at = 18446744073709551615 }\n";
    let proven_sources = [
        "u0 f(&mut S s) { if s.at >= s.limit { return }\n s.at += 1 }",
        "u0 f(&mut S s) { if s.at >= s.v.len { return }\n x := s.v[s.at]\n s.at += 1 }",
        "u0 f(mut S s) { if s.at < s.limit { s.at += 1 } }",
        "u0 f(&mut S s: s.at < s.limit) { s.at += 1 }",
        // a call that writes no `usize` keeps the bound (its write summary); one that may ends the precondition,
        // and the test after it re-establishes the bound
        "u0 f(&mut S s) { if s.at >= s.limit { return }\n discard pick(0)\n s.at += 1 }",
        "u0 f(&mut S s: s.at < s.v.len) { g(s)\n if s.at >= s.v.len { return }\n s.at += 1 }",
    ];
    for src in proven_sources {
        assert_eq!(checked(&format!("{s}{src}")), Vec::new(), "{src}");
    }
    let kept = [
        // `at <= limit` allows `at == usize::MAX`
        "u0 f(&mut S s) { if s.at > s.limit { return }\n s.at += 1 }",
        "u0 f(&mut S s: s.at <= s.limit) { s.at += 1 }",
        "u0 f(&mut S s, usize n) { if s.at >= s.limit { return }\n s.at = n\n s.at += 1 }",
        "u0 f(&mut S s) { if s.at >= s.limit { return }\n g(s)\n s.at += 1 }",
        "u0 f(&mut S s: s.at < s.limit) { g(s)\n s.at += 1 }",
        // `t` may link the same struct as `s`
        "u0 f(&mut S s, &mut S t, usize n) { if s.at >= s.limit { return }\n t.at = n\n s.at += 1 }",
        "u0 f(mut S s, usize n) { if s.at >= s.limit { return }\n r := &mut s\n r.at = n\n s.at += 1 }",
    ];
    for src in kept {
        assert_eq!(checked(&format!("{s}{src}")), vec![Add], "{src}");
    }
}

/// A parser over a token stream behind a `mut` link (reported by a user): the precondition `ts.pointer <
/// ts.tokens.len` ends at the call of `parse_number`, which may move the pointer, and the test after it establishes
/// the bound again for the increment.
#[test]
fn ranges_increment_of_a_token_pointer() {
    let out = run(include_str!("../../../../tests/programs/overflow_token_pointer.oof"));
    assert_eq!(out.checked("parse_number"), Vec::new());
    assert_eq!(out.checked("parse_add_sub"), Vec::new());
}

/// A cast to a narrower type wraps: the value is not the source's.
#[test]
fn ranges_truncating_casts_are_unknown() {
    assert_eq!(checked("u8 f(i64 x) { if x >= 200 { if x < 300 { return x as u8 - 200 } }\n 0 }"), vec![Sub]);
    assert_eq!(checked("u32 f(i32 x) { x as u32 + 1 }"), vec![Add]);
    assert_eq!(checked("i64 f(f64 x) { x as i64 + 1 }"), vec![Add]);
}

/// A condition that may hold without the comparison says nothing about its operands.
#[test]
fn ranges_disjunctions_do_not_refine() {
    assert_eq!(checked("u8 f(u8 x) { if x < 10 || any() { return x + 1 }\n 0 }"), vec![Add]);
    assert_eq!(checked("u8 f(u8 x) { if x >= 10 && any() { return 0 }\n x + 1 }"), vec![Add]);
    assert_eq!(checked("u8 f(u8 x) { c := any() && x < 10\n if any() { return x + 1 }\n 0 }"), vec![Add]);
}

#[test]
fn ranges_of_recursive_functions_are_sound() {
    let o = run("u64 f(u64 n) { if n == 0 { return 1 }\n f(n - 1) * 2 }\nu8 main() { 0 }");
    assert_eq!(o.checked("f"), vec![Mul]);
}

/// Mutable globals are not constants.
#[test]
fn ranges_mutable_globals_are_unknown() {
    assert_eq!(checked("@tls mut i64 M = 10\ni64 f(i64 x) { x % M + 1 }"), vec![Add]);
}

#[test]
fn full_mode_keeps_every_overflow_check() {
    let src = "u0 f(usize n) { mut i := 0usize\n while i < n { i += 1 } }\nu8 main() { 0 }";
    assert_eq!(run_in_mode(src, HbcMode::Full).checked("f"), vec![Add]);
    assert!(run(src).all_unchecked("f"));
}

/// Widening happens at the targets of back edges: one per loop.
#[test]
fn loop_heads_are_the_targets_of_back_edges() {
    let o = run("u0 f(usize n) { mut i := 0usize\n while i < n { for j in 0..i { x := any() }\n i += 1 }\n \
                 if n > 2 { x := any() } }\nu1 any() { true }\nu8 main() { 0 }");
    let heads = |f: &str| loop_heads(&o.mir.bodies[&o.def(f)]).into_iter().filter(|head| *head).count();
    assert_eq!(heads("f"), 2);
    assert_eq!(heads("any"), 0);
}

// ---- field range invariants ----

/// A generator whose state every store keeps below 2^31, and code using it.
const RNG: &str = "@copy struct Rng(u64 state)\n\
                   impl Rng { u64 mut.next() { this.state = (this.state * 1103515245 + 12345) % 2147483648\n \
                   this.state >> 4 } }\n";

/// The operations of `f` that keep their check, in a program with the generator, `rest` and a `main` running it.
fn checked_with_rng(rest: &str) -> Vec<BinOp> {
    let main = "u8 main() { mut r := Rng(7)\n x := r.next()\n 0 }";
    run(&format!("{ANY}{RNG}{rest}\n{main}")).checked("f")
}

#[test]
fn ranges_of_fields_stored_within_bounds() {
    let o = run(&format!("{RNG}u8 main() {{ mut r := Rng(7)\n x := r.next()\n 0 }}"));
    assert!(o.all_unchecked("next"));
    // loads anywhere in the program, also through links and inside other values
    assert_eq!(checked_with_rng("u64 f(&Rng r) { r.state * 1000 }"), vec![]);
    let nested = "struct W(Rng rng, i64 n)\nu64 f(&mut W w) { x := w.rng.next()\n w.rng.state * 1000 }";
    assert_eq!(checked_with_rng(nested), vec![]);
    // stores by callees through a link to the whole value are stores like any other
    let reset = "u0 reset(&mut Rng r) { r.state = 2147483647 }\nu64 f(&Rng r) { r.state * 2 + 1 }";
    assert_eq!(checked_with_rng(reset), vec![]);
    // whole values are copied and replaced: they hold the invariant already
    let copies = "u64 f(&mut Rng r, Rng other) { *r = other\n mut c := *r\n c.state + r.state }";
    assert_eq!(checked_with_rng(copies), vec![]);
}

#[test]
fn ranges_of_fields_with_an_unbounded_store_are_unknown() {
    assert_eq!(checked_with_rng("u64 f(&mut Rng r, u64 x) { r.state = x\n r.state * 3 }"), vec![Mul]);
    assert_eq!(checked_with_rng("u64 f(u64 x) { r := Rng(x)\n r.state * 3 }"), vec![Mul]);
    assert_eq!(checked_with_rng("u64 f(&mut Rng r) { r.state = pick(0) as u64\n r.state * 3 }"), vec![Mul]);
    assert_eq!(checked_with_rng("u64 f(&mut Rng r) { r.state += 1\n r.state * 3 }"), vec![Add, Mul]);
    // a store in a function that is never called counts, too
    let small = "u0 unused(&mut Rng r) { r.state = 4294967296 }\nu64 f(&Rng r) { r.state * 2 }";
    assert_eq!(checked_with_rng(small), vec![]);
    let large = "u0 unused(&mut Rng r) { r.state = 18446744073709551615 }\nu64 f(&Rng r) { r.state * 2 }";
    assert_eq!(checked_with_rng(large), vec![Mul]);
    // the initializer of a global constructs a value
    assert_eq!(checked_with_rng("Rng G = Rng(18446744073709551615)\nu64 f(&Rng r) { r.state * 2 }"), vec![Mul]);
}

/// A field written through a link or a raw pointer to it, or reachable by foreign code, has no invariant.
#[test]
fn ranges_of_fields_written_behind_the_analysis_are_unknown() {
    let linked = "u0 set(&mut u64 p) { *p = 18446744073709551615 }\n\
                  u64 f(&mut Rng r) { set(&mut r.state)\n r.state * 3 }";
    assert_eq!(checked_with_rng(linked), vec![Mul]);
    let swapped = "u64 f(&mut Rng r, u64 x) { mut y := x\n swap(&mut r.state, &mut y)\n r.state * 3 }";
    assert_eq!(checked_with_rng(swapped), vec![Mul]);
    let raw = "u64 f(&mut Rng r) { p := &mut r.state as #mut u64\n unsafe { *p = 18446744073709551615 }\n \
               r.state * 3 }";
    assert_eq!(checked_with_rng(raw), vec![Mul]);
    let raw_struct = "u64 f(&mut Rng r) { p := r as #mut Rng\n r.state * 3 }";
    assert_eq!(checked_with_rng(raw_struct), vec![Mul]);
    let forged = "u64 f(&Rng r, usize a) { p := a as #mut u8\n r.state * 3 }";
    assert_eq!(checked_with_rng(forged), vec![Mul]);
    let foreign = "extern \"C\" { u0 fill(#mut Rng r) }\nu64 f(&Rng r) { r.state * 3 }";
    assert_eq!(checked_with_rng(foreign), vec![Mul]);
    // an immutable link to the field does not write it
    let read = "u64 get(&u64 p) { *p }\nu64 f(&Rng r) { get(&r.state) + r.state * 3 }";
    assert_eq!(checked_with_rng(read), vec![Add]);
}

/// Invariants belong to a field of a type, not to a field name.
#[test]
fn ranges_of_fields_are_per_type() {
    let o = run("@copy struct A(u8 n)\n@copy struct B(u8 n)\n\
                 u8 fa(&A a) { a.n + 1 }\nu8 fb(&B b) { b.n + 1 }\n\
                 u8 main() { a := A(10)\n b := B(255)\n 0 }");
    assert!(o.all_unchecked("fa"));
    assert_eq!(o.checked("fb"), vec![Add]);
}

/// Without monomorphization, the instances of a generic struct share the invariants of the fields declared with an
/// integer type; a field of a parameter type has none.
#[test]
fn ranges_of_fields_of_generic_structs() {
    let o = run_unmonomorphized("@copy struct Tagged[T](T value, u8 tag)\n\
                 u8 tag(&Tagged[u8] t) { t.tag + 1 }\nu8 value(&Tagged[u8] t) { t.value + 1 }\n\
                 u8 main() { a := Tagged[u8](1, 10)\n b := Tagged[i64](7, 20)\n 0 }");
    assert!(o.all_unchecked("tag"));
    assert_eq!(o.checked("value"), vec![Add]);
    let wide = run_unmonomorphized("@copy struct Tagged[T](T value, u8 tag)\nu8 tag(&Tagged[u8] t) { t.tag + 1 }\n\
                    u8 main() { a := Tagged[u8](1, 10)\n b := Tagged[i64](7, 255)\n 0 }");
    assert_eq!(wide.checked("tag"), vec![Add]);
}

/// The shifts of `f` in `src` (followed by an empty `main`), each with whether it keeps its check of the amount.
fn shifts(src: &str) -> Vec<bool> {
    let o = run(&format!("{ANY}{src}\nu8 main() {{ 0 }}"));
    let statements = o.mir.bodies[&o.def("f")].blocks.iter().flat_map(|bb| &bb.statements);
    statements
        .filter_map(|st| match &st.kind {
            StatementKind::Assign(_, Rvalue::Binary(BinOp::Shl | BinOp::Shr, ..)) => Some(true),
            StatementKind::Assign(_, Rvalue::UncheckedBinary(BinOp::Shl | BinOp::Shr, ..)) => Some(false),
            _ => None,
        })
        .collect()
}

#[test]
fn ranges_shifts_by_amounts_in_range() {
    // a constant amount below the width of the shifted type, also with a result that wraps
    assert_eq!(shifts("usize f() { 1 << 30 }"), vec![false]);
    assert_eq!(shifts("u8 f(u8 x) { x << 7 }"), vec![false]);
    assert_eq!(shifts("i64 f(i64 x) { x >> 63 }"), vec![false]);
    // the amount is a bounded counter, or masked
    assert_eq!(shifts("u64 f(u64 x) { mut u64 s = 0\n for i in 0..64u64 { s += x >> i }\n s }"), vec![false]);
    assert_eq!(shifts("u32 f(u32 x, u32 n) { x << (n & 31) }"), vec![false]);
}

#[test]
fn ranges_shifts_by_amounts_out_of_range_keep_their_check() {
    assert_eq!(shifts("u32 f(u32 x, u32 n) { x << n }"), vec![true]);
    assert_eq!(shifts("u8 f(u8 x, u1 b) { n := if b { 8u32 } else { 7u32 }\n x << n }"), vec![true]);
    assert_eq!(shifts("i32 f(i32 x, i32 n) { if n < 32 { return x >> n }\n 0 }"), vec![true]);
    assert_eq!(shifts("u64 f(u64 x) { mut u64 s = 0\n for i in 0..=64u64 { s += x >> i }\n s }"), vec![true]);
}

/// `!c` holds the negation of what `c` holds, also of the intervals the value of `a && b` implies; and a length known
/// not to be 0 (order facts of the bounds analysis) can be decremented.
#[test]
fn ranges_negated_conditions() {
    assert!(proven("u8 f(u8 x) { if !(x < 100) { return 0 }\n x + 2 }"));
    assert!(proven("u8 f(u8 x, u8 y) { if !(x < 100 && y < 100) { return 0 }\n x + y }"));
    assert!(proven("u8 f(u8 x, u8 y) { if x >= 100 || y >= 100 { return 0 }\n x + y }"));
    assert!(proven("i64 f([]i64 a) { if a.len == 0 { return 0 }\n a[a.len - 1] }"));
    assert!(proven("usize f(usize n) { if !(n != 0) { return 0 }\n n - 1 }"));
    assert_eq!(checked("u8 f(u8 x) { if !(x >= 10 && any()) { return x + 1 }\n 0 }"), vec![Add]);
    assert_eq!(checked("usize f(usize n) { if n == 0 || any() { return n - 1 }\n 0 }"), vec![Sub]);
}

/// Lengths of a sequence read twice while it keeps its length are the same value, also where the sequence is destroyed
/// in between (at the end of the function): a length known not to be 0 (or at least `k`) where it is first read, or
/// after a `push`, can be decremented where it is read again (`n - 1` without a bounds check nearby).
#[test]
fn ranges_repeated_length_reads() {
    let proven_sources = [
        "usize f([]i64 a) { if a.len == 0 { return 0 }\n a.len - 1 }",
        "usize f([]i64 a) { if a.len == 0 { return 0 }\n x := a.len - 1\n x }",
        "usize f([]i64 a) { if a.len > 0 { return a.len - 1 }\n 0 }",
        "usize f([]i64 a) { if a.len < 2 { return 0 }\n a.len - 2 }",
        "usize f([]i64 a) { n := a.len\n if n == 0 { return 0 }\n a.len - 1 }",
        "usize f(mut [i64] v) { mut usize s = 0\n while v.len != 0 { s = v.len - 1\n discard v.pop() }\n s }",
        "struct S([i64] v)\nusize f(&S s) { if s.v.len == 0 { return 0 }\n s.v.len - 1 }",
        // a `push` leaves its array not empty
        "usize f(mut [i64] v) { v.push(1)\n v.len - 1 }",
        "struct S([i64] v)\nusize f(&mut S s) { s.v.push(1)\n s.v.len - 1 }",
    ];
    for src in proven_sources {
        assert!(proven(src), "{src}");
    }
    // the length may have changed (or is another one) between the test and the subtraction
    let changed = [
        "usize f(mut [i64] v) { if v.len == 0 { return 0 }\n discard v.pop()\n v.len - 1 }",
        "usize f(mut []i64 a, []i64 b) { if a.len == 0 { return 0 }\n a = b\n a.len - 1 }",
        // (the old array is destroyed before it is replaced)
        "usize f(mut [i64] v, [i64] w) { if v.len == 0 { return 0 }\n v = w\n v.len - 1 }",
        "u0 shrink(&mut [i64] v) { discard v.pop() }\n\
         usize f(mut [i64] v) { if v.len == 0 { return 0 }\n shrink(&mut v)\n v.len - 1 }",
        "usize f(mut [i64] v) { l := &mut v\n if v.len == 0 { return 0 }\n *l = new [i64]\n v.len - 1 }",
        "struct S([i64] v)\nu0 g(&mut S s) { discard s.v.pop() }\n\
         usize f(&mut S s) { if s.v.len == 0 { return 0 }\n g(s)\n s.v.len - 1 }",
        "usize f([]i64 a, []i64 b) { if a.len == 0 { return 0 }\n b.len - 1 }",
        "usize f(mut [i64] v) { v.push(1)\n discard v.pop()\n v.len - 1 }",
        "usize f(mut [i64] v, mut [i64] w) { v.push(1)\n w.len - 1 }",
    ];
    for src in changed {
        assert_eq!(checked(src), vec![Sub], "{src}");
    }
}

/// The results of the compiler-known functions (`known_results`): `max` and `min` return one of their arguments and
/// are ordered with them, `clamp` lies between its bounds.
#[test]
fn ranges_results_of_known_functions() {
    assert!(proven("u64 f(u32 s) { 150 - (s.min(20) * 5) as u64 }"));
    assert!(proven("usize f(usize m, usize w) { m - w.min(m) }"));
    assert!(proven("u8 f(u8 x) { x.min(100) + x.clamp(0, 100) + 50 }"));
    // a receiver read from a field may be any value of its type: the minimum is still at most 20
    assert!(proven("struct G(u32 score)\nu64 f(&G g) { 150 - (g.score.min(20) * 5) as u64 }"));
    // `used + 1 <= max`, and `used <= used + 1`
    assert_eq!(checked("usize f(usize w, usize u) { (w / 2).max(u + 1) - u }"), vec![Add]);
}

#[test]
fn ranges_results_of_known_functions_keep_what_they_cannot_prove() {
    // the larger of two `u8` values may be 255
    assert_eq!(checked("u8 f(u8 x) { x.max(1) + 1 }"), vec![Add]);
    // `k <= m` ends where the copy of `m` is rewritten
    assert_eq!(checked("usize f(usize m, usize w) { k := w.min(m)\n mut n := m\n n = pick(0)\n n - k }"), vec![Sub]);
    // `n = n.min(5)` is at most 5 and at most the old `n`, not at least it
    assert_eq!(checked("usize f(usize n0, usize w) { mut n := n0\n mut v := n\n n = n.min(5)\n n - v }"), vec![Sub]);
    // a function of the program is no known function
    assert_eq!(checked("usize min(usize a, usize b) { b }\nusize f(usize m, usize w) { m - min(w, m) }"), vec![Sub]);
}

/// Characters are bytes: comparisons with character constants bound the byte (`b - 'A' as u8` after `b >= 'A'`).
#[test]
fn ranges_characters_are_bytes() {
    assert!(proven("u8 f(u8 b) { if b >= 'A' as u8 && b <= 'Z' as u8 { return b - 'A' as u8 + 26 }\n 0 }"));
    assert!(proven("char f(char c) { if c >= 'A' && c <= 'Z' { return (c as u8 + 32) as char }\n c }"));
    assert!(proven("char f(u8 v) { if v < 10 { return ('0' as u8 + v) as char }\n 'x' }"));
    // a byte of any value
    assert_eq!(checked("u8 f(char c) { c as u8 + 1 }"), vec![Add]);
    assert_eq!(checked("char f(char c) { if c <= 'z' { return (c as u8 + 200) as char }\n c }"), vec![Add]);
}

/// A sequence of elements that occupy memory has at most `isize::MAX` elements (`length_bound`): its length, and a
/// value at most a length, has room for another length or a constant up to `2^63` in a `usize`.
#[test]
fn ranges_lengths_leave_room() {
    assert!(proven("usize f([]char t) { t.len + 2 }"));
    assert!(proven("usize f([]u8 a, []u64 b) { a.len + b.len }"));
    assert!(proven("usize f([]char t) { mut i := 0usize\n mut n := 0usize\n while i < t.len { n = i + 1\n i += 3 }\n n }"));
    assert!(proven("isize f([u32] v) { v.len as isize - 1 }"));
    // `i + 1 < t.len` bounds `i`: the step after it is proven (the test itself is not: `i` may be anything there)
    assert_eq!(checked("usize f([]char t) { mut i := 0usize\n while i + 1 < t.len { i += 2 }\n i }"), vec![Add]);
    // the sum of two lengths fits, but has no room for more; a cast to a narrower type wraps
    assert_eq!(checked("usize f([]u8 a, []u8 b) { a.len + b.len + 2 }"), vec![Add]);
    assert_eq!(checked("u32 f([]u8 a) { a.len as u32 + 1 }"), vec![Add]);
}

/// The payload of an optional integer local: `index_of` returns an index below a length.
#[test]
fn ranges_payloads_of_optionals() {
    assert!(proven("usize f([]char t) { c := t.index_of(&':') else return 0\n c + 1 }"));
    assert!(proven("usize f([]char t) { c := t.last_index_of(&'/') else 0\n c + 1 }"));
    assert!(proven("?usize g(u8 x) { if x > 3 { return none }\n some(x as usize) }\nusize f(u8 x) { c := g(x) else 0\n c + 1 }"));
    // a payload that may be anything
    let any_payload = "?usize g(usize x) { some(x) }\n";
    assert_eq!(checked(&format!("{any_payload}usize f(usize x) {{ c := g(x) else return 0\n c + 1 }}")), vec![Add]);
    assert_eq!(
        checked(&format!(
            "{any_payload}usize f([]char t, usize x) {{ mut o := t.index_of(&':')\n o = g(x)\n c := o else return 0\n c + 1 }}"
        )),
        vec![Add]
    );
}

#[test]
fn ranges_counters_once_per_round() {
    // a counter incremented at most once per round stays at most the loop's counter, which is below the length
    assert!(proven("usize f([]u8 s) { mut n := 0usize\n for b in s { if b == 0 { n += 1 } }\n n }"));
    assert!(proven("usize f([]u8 s) { mut n := 0usize\n for b in s { x := b\n n += 1 }\n n }"));
    assert!(proven("usize f([]u8 s) { mut n := 0usize\n for i in 0..s.len { if s[i] > 0 { n += 1 } }\n n }"));
    let while_loop = "mut i := 0usize\n while i < s.len { if any() { n += 1 }\n i += 1 }";
    assert!(proven(&format!("usize f([]u8 s) {{ mut n := 0usize\n {while_loop}\n n }}")));
    // twice a round, or by two: a slice has at most `isize::MAX` elements, and twice as many still fit into a `usize`
    assert!(proven("usize f([]u8 s) { mut n := 0usize\n for b in s { n += 1\n n += 1 }\n n }"));
    assert!(proven("usize f([]u8 s) { mut n := 0usize\n for b in s { n += 2 }\n n }"));
    // by three, nested loops, a start above 0: the bound does not follow
    assert_eq!(checked("usize f([]u8 s) { mut n := 0usize\n for b in s { n += 3 }\n n }"), vec![Add]);
    let nested = "for b in s { for c in s { n += 1 } }";
    assert_eq!(checked(&format!("usize f([]u8 s) {{ mut n := 0usize\n {nested}\n n }}")), vec![Add]);
    assert_eq!(checked("usize f([]u8 s, usize k) { mut n := k\n for b in s { n += 1 }\n n }"), vec![Add]);
    // the loop's counter bounds the value, not its type: a `u8` counter over a long slice may overflow
    assert_eq!(checked("u8 f([]u8 s) { mut n := 0u8\n for b in s { n += 1 }\n n }"), vec![Add]);
}

// ---- operations that always fail ----

/// The messages of the errors about operations that always fail, for `src` (with `main`) in both modes, which must
/// agree.
fn always_failing(src: &str) -> Vec<String> {
    let errors = |mode| run_in_mode(src, mode).errors();
    let optimized = errors(HbcMode::Optimized);
    assert_eq!(optimized, errors(HbcMode::Full), "the modes disagree");
    optimized
}

#[test]
fn always_failing_operations_of_variables() {
    let overflow = "this arithmetic always overflows: the result 4294967298 does not fit `u32`";
    let src = "u32 f() { x := u32::MAX\n x + 3 }\nu8 main() { f() as u8 }";
    assert_eq!(always_failing(src), vec![overflow]);
    // the code after an operation that always fails is analysed as if its check had passed
    let src = "u32 f() { z := 0u32\n x := u32::MAX\n y := x + 3\n y / z }\nu8 main() { f() as u8 }";
    assert_eq!(always_failing(src), vec![overflow, "division by zero: the divisor is always 0"]);
    let src = "u8 f(u8 v) { n := 9u32\n v << n }\ni8 g() { m := i8::MIN\n -m }\nu8 main() { f(1) + g() as u8 }";
    let negation = "this arithmetic always overflows: the result 128 does not fit `i8`";
    assert_eq!(always_failing(src), vec!["shift by 9 is out of range for `u8`", negation]);
    // every possible result overflows: the result is known as a bound only
    let src = "u8 f(u1 b) { x := if b { 200u8 } else { 250u8 }\n x * 2 }\nu8 main() { f(true) }";
    assert_eq!(always_failing(src), vec!["this arithmetic always overflows: the result is at least 400 and does not fit `u8`"]);
}

#[test]
fn always_failing_operations_leave_the_code_after_them_reachable() {
    // the operations after `x + 3` keep their checks (they are panic sites and get notes) like reachable code;
    // `x + 3` itself, an error, no longer constrains its result
    let out = run("u32 f(u32 w) { x := u32::MAX\n y := x + 3\n a := y + w\n a / w }\nu8 main() { f(0) as u8 }");
    let checked: Vec<BinOp> = out.mir.bodies[&out.def("f")]
        .blocks
        .iter()
        .flat_map(|bb| &bb.statements)
        .filter_map(|st| match &st.kind {
            StatementKind::Assign(_, Rvalue::Binary(op, ..)) => Some(*op),
            _ => None,
        })
        .collect();
    assert_eq!(checked, vec![Add, BinOp::Div]);
}

#[test]
fn always_failing_needs_every_value_to_fail() {
    // the largest value on one path only
    assert!(always_failing("u32 f(u1 b) { mut x := 5u32\n if b { x = u32::MAX }\n x + 3 }\nu8 main() { f(false) as u8 }").is_empty());
    // a loop counter and a guarded increment
    assert!(always_failing("u8 f() { mut i := 0u8\n while i < 255 { i = i + 1 }\n i }\nu8 main() { f() }").is_empty());
    assert!(always_failing("u32 f(u32 x) { if x < u32::MAX { x + 1 } else { 0 } }\nu8 main() { f(3) as u8 }").is_empty());
    // unreachable operations
    assert!(always_failing("u32 f() { x := u32::MAX\n if false { return x + 1 }\n 0 }\nu8 main() { f() as u8 }").is_empty());
}

/// An operation whose operands have the same values in every state (the elements of a constant array) fails or not
/// regardless of the paths to it, but it is reported only where it is reachable.
#[test]
fn always_failing_operations_on_values_known_in_every_state() {
    let src = "u8 f() { a := [200u8, 100]\n a[0] + a[1] }\nu8 main() { f() }";
    assert_eq!(always_failing(src), vec!["this arithmetic always overflows: the result 300 does not fit `u8`"]);
    let src = "u8 f(usize i) { a := [200u8, 250]\n a[i] + a[1] }\nu8 main() { f(0) }";
    let at_least = "this arithmetic always overflows: the result is at least 450 and does not fit `u8`";
    assert_eq!(always_failing(src), vec![at_least]);
    let unreachable = "u8 f() { a := [200u8, 100]\n if false { return a[0] + a[1] }\n 0 }\nu8 main() { f() }";
    assert!(always_failing(unreachable).is_empty());
    assert!(always_failing("u8 f(usize i) { a := [20u8, 100]\n a[i] + a[1] }\nu8 main() { f(0) }").is_empty());
}

/// The elements of an array local assigned only literals of constants, and of the slices of it, are in the range of
/// the constants (`elements`): a sum of two of them, or a running sum over a constant number of them in a narrow
/// type, cannot overflow.
#[test]
fn ranges_of_elements_of_constant_arrays() {
    assert!(proven("u8 f() { a := [3u8, 5, 6]\n a[0] + a[2] }"));
    assert!(proven("u8 f(usize i) { a := [3u8, 5, 6]\n a[i] * 20 }"));
    assert!(proven("u8 f() { a := [3u8, 5, 6]\n s := a[1..]\n s[0] + 200 }"));
    // an element written, or a parameter, is any value
    assert_eq!(checked("u8 f() { mut a := [3u8, 5, 6]\n a[1] = 250\n a[0] + a[1] }"), vec![Add]);
    assert_eq!(checked("u8 f([u8; 3] a) { a[0] + 1 }"), vec![Add]);
    assert_eq!(checked("u8 f() { mut a := [3u8, 5, 6]\n s := &mut a\n s[0] = 255\n a[0] + 1 }"), vec![Add]);
}

/// The range of an element a function returns of a slice parameter is that of the constant array its caller passes.
#[test]
fn ranges_of_elements_returned_by_callees() {
    let o = run("u8 slot([]u8 s, usize i) { s[i] }\nu8 f(usize i) { a := [3u8, 5, 6]\n slot(a[..], i) * 20 }\n\
                 u8 g([]u8 v, usize i) { slot(v, i) * 20 }\nu8 main() { 0 }");
    assert!(o.all_unchecked("f"));
    assert_eq!(o.checked("g"), vec![Mul]);
}

/// The counts of bits are at most the width of the type.
#[test]
fn counts_of_bits() {
    let count = |of: &str| format!("u8 f(u8 x, u64 y, i8 z) {{ ({of}) as u8 + 191 }}");
    for method in ["count_ones", "count_zeros", "leading_zeros", "leading_ones", "trailing_zeros", "trailing_ones"] {
        assert!(proven(&count(&format!("y.{method}()"))));
        assert!(proven(&count(&format!("z.{method}()"))));
        assert_eq!(checked(&count(&format!("y.{method}()")).replace("+ 191", "+ 192")), vec![Add]);
    }
    assert_eq!(checked("u8 f(u8 x) { x.count_ones() as u8 + 248 }"), vec![Add]);
}
