//! Optionals, owners, links, arrays, slices and growable arrays.

use super::*;

// ------------------------------------------------------------------------------------------------
// optionals
// ------------------------------------------------------------------------------------------------

#[test]
fn optionals() {
    let t = ok_main(
        "?u32 a = none\n?u32 b = some(5)\n?u32 c = 5\nu32 v = b else 0\nu32 w = b?!\n?u32 x = a else b else none\nu1 e = a == none\nu1 f = a == some(3)",
    );
    assert!(has_coercion(&t, Coercion::WrapSome));
    assert_eq!(local_ty(&t, "x"), "?u32");
    err_main("u32 a = 1\nb := a else 2", "the left operand of `else` must be an optional");
    err_main("u32 a = 1\nb := a?!", "`?!` can only be applied to an optional");
    // `!!` handles errors of calls only (D76)
    err_main("?u32 a = none\nb := a!!", "found a value of type `?u32`; unwrap an optional with `?!`");
    ok("u32 f(?u32 o) { u32 n = o else return 0; n }\nu8 main() { 0 }");
    // D222: `else return none` is the idiom to give `none` back to the caller; the jump diverges
    ok("?u32 f(?u32 a) { x := a else return none\n x + 1 }\nu8 main() { 0 }");
    ok("?usize f(?[u32] a) { v := a else { return none }\n v.len }\nu8 main() { 0 }");
    ok("?u32 f(?u32 a) !Bad { x := a else return none\n x }\n@copy enum Bad(X)\nu8 main() { 0 }");
    err("u32 f(?u32 a) { a else return none }\nu8 main() { 0 }", "expected `u32`, found `?never`");
}

/// D221: `a else b as T` converts the whole `else` expression; the conversion of the fallback alone still needs
/// parentheses, and the explicit parentheses around the whole expression keep working.
#[test]
fn cast_after_coalesce_converts_the_whole_expression() {
    let t = ok_main("?u32 a = some(5)\nx := a else 7 as u64\ny := (a else 7) as u64");
    assert_eq!(local_ty(&t, "x"), "u64");
    assert_eq!(local_ty(&t, "y"), "u64");
    err_main("?u32 a = some(5)\nx := a else (7 as u64)", "u64");
    // a cast in arithmetic stays in the right operand
    ok_main("?f64 a = none\nu32 n = 3\nf64 x = a else n as f64 / 2.0");
}

/// D222: optional chains are `none` if an operand of `?.` is, flatten optional results, and are statements if the
/// value has type `u0`.
#[test]
fn optional_chains() {
    let bag = "struct Bag([u32] items, ?u32 best, ?*Bag next)\nimpl Bag {\n pub usize .count() { this.items.len }\n \
               pub ?u32 .first() { none }\n pub u0 mut.add(u32 v) { this.items.push(v) }\n}\n";
    let t = ok(&format!(
        "{bag}u8 main() {{\n mut ?Bag b = none\n n := b?.count()\n f := b?.first()\n best := b?.best\n \
         deep := b?.next?.first()\n len := b?.items.len\n e := b?.items[0]\n b?.add(1)\n b?.best = some(3)\n 0\n}}"
    ));
    assert_eq!(local_ty(&t, "n"), "?usize");
    // `?U` results are not wrapped again
    assert_eq!(local_ty(&t, "f"), "?u32");
    assert_eq!(local_ty(&t, "best"), "?u32");
    assert_eq!(local_ty(&t, "deep"), "?u32");
    assert_eq!(local_ty(&t, "len"), "?usize");
    assert_eq!(local_ty(&t, "e"), "?u32");
    // the hidden payloads are named like the source writes them, which is no variable name
    assert!(main_body(&t).locals.iter().any(|l| l.name == "b?" && !l.has_source_name()));
    err(&format!("{bag}u8 main() {{\n Bag p = Bag(new [u32], none, none)\n x := p?.count()\n 0\n}}"), "`?.` can only follow an optional, found `Bag`");
    assert_eq!(
        fixed(&format!("{bag}u8 main() {{\n Bag p = Bag(new [u32], none, none)\n x := p?.count()\n 0\n}}"), "can only follow"),
        format!("{bag}u8 main() {{\n Bag p = Bag(new [u32], none, none)\n x := p.count()\n 0\n}}")
    );
    err_labeled(
        &format!("{bag}u8 main() {{\n ?Bag b = none\n b?.add(1)\n 0\n}}"),
        "cannot call the mutating method `add` through `?.` on this place",
        &["`b` is declared here without `mut`"],
    );
    err(&format!("{bag}u0 f(&?Bag b) {{ b?.add(1) }}\nu8 main() {{ 0 }}"), "through `?.` on a read-only link");
    err(&format!("{bag}u0 f(&?Bag b) {{ b?.best = none }}\nu8 main() {{ 0 }}"), "cannot assign to it through `?.`");
    // a reading chain on a place links it only for reading: a shared link next to it is fine
    ok(&format!("{bag}u8 main() {{\n mut ?Bag b = none\n r := &b\n n := b?.count()\n m := r?.count()\n 0\n}}"));
}

#[test]
fn optional_pattern_conditions() {
    ok(
        "?i32 find() { none }\nu8 main() {\n if some(i) = find() { i32 j = i }\n mut ?i32 o = some(3)\n while some(n) = o { o = none }\n 0\n}",
    );
}

#[test]
fn optional_link_restriction() {
    err(
        &format!("{}u8 main() {{ ?Point x = some(Point(1, 2)); r := &x?!; 0 }}", POINT),
        "inline payload of an optional",
    );
    ok(&format!("{}u8 main() {{ ?*Point x = some(new Point(1, 2)); r := &*x?!; 0 }}", POINT));
    // D33 also covers fields, array elements and slices inside the payload, but not other storage it refers to
    err_main("?[i32; 3] a = some([1, 2, 3])\n[]i32 s = a?![0..2]", "inline payload of an optional");
    err(&format!("{}u8 main() {{ ?Point x = some(Point(1, 2)); r := &x?!.y; 0 }}", POINT), "inline payload");
    ok_main("mut b := new [1, 2]\n?[]i32 o = some(b[0..2])\n&i32 e = &o?![0]");
}

// ------------------------------------------------------------------------------------------------
// owners, links, slices, arrays, buffers
// ------------------------------------------------------------------------------------------------

#[test]
fn owner_to_link_coercions() {
    let t = ok(&format!(
        "{}i32 get(&Point p) {{ p.x }}\nu0 set(&mut Point p) {{ p.x = 1 }}\nu8 main() {{\n mut a := new Point(1, 2)\n i32 v = get(a)\n set(a)\n &Point r = a\n 0\n}}",
        POINT
    ));
    assert!(has_coercion(&t, Coercion::OwnerToLink));
    ok(&format!("{}u0 set(&mut Point p) {{ p.x = 1 }}\nu8 main() {{ a := new Point(1, 2); set(a); 0 }}", POINT));
    err(
        &format!(
            "{}u0 set(&mut Point p) {{ p.x = 1 }}\nu8 main() {{ mut *Point a = new Point(1, 2); set(a); 0 }}",
            POINT
        ),
        "a read-only owner `*T` gives only immutable links",
    );
    ok(&format!("{}u8 main() {{ mut Point a = Point(1, 2); &mut Point w = &mut a; &Point r = w; 0 }}", POINT));
    err(
        &format!("{}u8 main() {{ Point a = Point(1, 2); &Point r = &a; &mut Point w = r; 0 }}", POINT),
        "immutable link cannot be converted",
    );
}

#[test]
fn optional_owner_to_optional_link() {
    let t =
        ok("struct Node(i32 value, ?*Node next)\ni64 sum(&Node n) { mut ?&Node cur = n.next; 0 }\nu8 main() { 0 }");
    assert!(has_coercion(&t, Coercion::OptionalOwnerToLink));
}

#[test]
fn arrays_and_slices() {
    let t = ok_main(
        "[u32; 5] a = [1, 2, 3, 4, 5]\n[]u32 all = &a\n[]u32 mid = a[1..4]\nu32 x = a[2]\nusize n = a.len\nn2 := mid.len\nz := [0u8; 64]\nmut [i32; 3] m = [1, 2, 3]\nm[0] = 5\n[]mut i32 ms = &mut m\nms[1] = 3",
    );
    assert!(has_coercion(&t, Coercion::ToSlice));
    assert_eq!(local_ty(&t, "z"), "[u8; 64]");
    assert_eq!(local_ty(&t, "n2"), "usize");
    err_main("[u32; 3] a = [1, 2, 3]\nx := a[3]", "index out of bounds: the length is 3 but the index is 3");
    err_main("[u32; 3] a = [1, 2, 3]\nx := a[3u8]", "index out of bounds: the length is 3 but the index is 3");
    err_main("[u32; 3] a = [1, 2, 3]\nx := a[200 as usize]", "the length is 3 but the index is 200");
    err_main("[u32; 3] a = [1, 2, 3]\nx := a[259 as u8]", "the length is 3 but the index is 3");
    err_main("[u32; 3] a = [1, 2, 3]\nx := a[-1 as usize]", "the length is 3 but the index is 18446744073709551615");
    err_main("mut [[u8; 2]; 2] n = [[1, 2], [3, 4]]\nn[1u8][5u8] = 3", "the length is 2 but the index is 5");
    // every conversion of a chain cuts the value, in both directions
    err_main("[u32; 3] a = [1, 2, 3]\nx := a[-1i8 as i16 as usize]", "the index is 18446744073709551615");
    err_main("[u32; 3] a = [1, 2, 3]\nx := a[3 as u8 as u16]", "the length is 3 but the index is 3");
    err_main("[u32; 3] a = [1, 2, 3]\nx := a[255u8 as i8 as u16]", "the length is 3 but the index is 65535");
    ok_main("[u32; 3] a = [1, 2, 3]\nx := a[2u8]\ny := a[258 as u8]\nz := a[1 as usize]");
    ok_main("[u32; 3] a = [1, 2, 3]\nx := a[258 as u16 as u8]\ny := a[65537 as u16 as u32]\nz := a[-255 as u8]");
    err_main("[u32; 3] a = [1, 2, 3]\nx := &a[1..2]", "a slice is not created with `&`");
    let t = ok_main("mut [u32; 3] a = [1, 2, 3]\nall := a[..]\ntail := a[1..]\n[]mut u32 m = a[..2]");
    assert_eq!(local_ty(&t, "all"), "[]u32");
    assert_eq!(local_ty(&t, "tail"), "[]u32");
    assert_eq!(local_ty(&t, "m"), "[]mut u32");
    err_main("[u32; 3] a = [1, 2, 3]\na[0] = 1", "not declared `mut`");
    err_main("a := [1, true]", "same type");
    err_main("[u32; 3] a = [1, 2, 3]\n[]mut u32 s = a[0..1]", "cannot create a mutable slice");
}

#[test]
fn growable_arrays() {
    let t = ok_main(
        "mut [u32] v = new [u32]\nv.push(1)\nv.push(2)\n[]u32 view = &v\nusize n = v.len\n?u32 last = v.pop()\nw := new [1, 2, 3]\nu32 first = v[0]",
    );
    assert_eq!(local_ty(&t, "w"), "[i32]");
    let b = main_body(&t);
    assert!(b.exprs.iter().any(|e| matches!(e.kind, ExprKind::Intrinsic { kind: Intrinsic::Push, .. })));
    err_main("v := new [u32]\nv.push(1)", "cannot modify this growable array");
    err_main("mut v := new [u32]\nv.push(true)", "mismatched types");
    err_main("mut v := new [u32]\nn := v.len()", "`len` is a field");
}

#[test]
fn buffer_literal_takes_expected_element_type() {
    let t = ok_main("[u8] v = new [1, 2]\nx := [none, some(1)]");
    assert_eq!(local_ty(&t, "v"), "[u8]");
    assert_eq!(local_ty(&t, "x"), "[?i32; 2]");
    let b = main_body(&t);
    assert!(b.exprs.iter().any(|e| matches!(e.kind, ExprKind::Lit(Lit::Int(1))) && ty_name(&t, e.ty) == "u8"));
}

#[test]
fn optional_link_weakening() {
    let t = ok("@copy struct N(i32 v, ?&mut N prev)\ni32 f(&mut N n) { ?&N p = n.prev; 0 }\nu8 main() { 0 }");
    assert!(has_coercion(&t, Coercion::LinkWeaken));
}

#[test]
fn new_forms() {
    let t = ok_main("p := new 5u32\nq := new ([0u8; 4])\nr := new u32(7)");
    assert_eq!(local_ty(&t, "p"), "*mut u32");
    assert_eq!(local_ty(&t, "q"), "*mut [u8; 4]");
    assert_eq!(local_ty(&t, "r"), "*mut u32");
}

#[test]
fn dereference() {
    ok_main("mut i32 a = 1\n&mut i32 r = &mut a\n*r = 2\ni32 b = *r + 1\np := new 5\ni32 c = *p");
    err_main("i32 a = 1\nb := *a", "cannot dereference a value of type `i32`");
}

/// Errors on places and fields name the declarations involved and suggest fixes (D87).
#[test]
fn place_and_field_errors_name_the_declarations() {
    let src = "u8 main() {\n x := 1\n x = 2\n 0 }";
    let d = error_with(src, "cannot assign to this place");
    assert_eq!(d.labels_by_line(src), vec!["2: `x` is declared here without `mut`"]);
    assert_eq!(d.hints(), vec!["declare the variable `mut`: `mut x`"]);
    let src = "@copy struct Point(i32 x, i32 y)\nu8 main() {\n p := Point(1, 2)\n i32 v = p.z\n 0 }";
    let d = error_with(src, "no field `z` on type `Point`");
    assert_eq!(d.labels_by_line(src), vec!["1: `Point` is declared here"]);
    assert!(d.notes.contains(&"the fields of `Point` are `x`, `y`".to_string()), "{:?}", d.notes);
    let src = "@copy struct Point(i32 width, i32 y)\nu8 main() {\n p := Point(1, 2)\n i32 v = p.widht\n 0 }";
    assert_eq!(error_with(src, "no field `widht`").hints(), vec!["a similar name exists: `width`"]);
    let src = "u8 main() {\n count := 1\n y := cuont + 1\n 0 }";
    assert_eq!(error_with(src, "cannot find value `cuont`").hints(), vec!["a similar name exists: `count`"]);
}

/// `[x; n]` of a move type clones `x` if its type implements `Clone` (also through a bound); otherwise the error
/// says why and proposes `@impl(Clone)` or the bound.
#[test]
fn repetitions_of_move_types_need_clone() {
    ok("@impl(Clone) struct N([char] t)\nu8 main() { a := [N(\"x\"); 3]\n b := new [N(\"y\"); 2]\n 0 }");
    ok("[T; 2] two[T: Clone](T x) { [x; 2] }\nu8 main() { 0 }");
    let src = "struct N([char] t)\nu8 main() { a := [N(\"x\"); 3]\n 0 }";
    let d = error_with(src, "cannot repeat a value of the move type `N`");
    assert!(d.hints().iter().any(|h| h.contains("@impl(Clone)")), "{d:?}");
    let d = error_with("[T; 2] two[T](T x) { [x; 2] }\nu8 main() { 0 }", "cannot repeat");
    assert!(d.hints().iter().any(|h| h.contains("`T: Clone`")), "{d:?}");
}

/// A length is computed as a number: one that does not fit `usize`, or a shift, product or negation without a
/// value in the range the compiler computes in, is an error and never its low bits.
#[test]
fn lengths_that_do_not_fit_are_errors() {
    err_main("a := [7u8; 18446744073709551615 + 4]", "the length 18446744073709551619 is too large");
    err_main("a := [7u8; (3 << 127) + 2 - (1 << 127)]", "overflow or division by zero in constant expression");
    let least = "(0 - 9223372036854775808 * (18446744073709551615 + 1))";
    err_main(&format!("a := [7u8; 3 - -{least} + {least}]"), "overflow or division by zero in constant expression");
    let t = ok_main("a := [7u8; (1 << 100 >> 98) - 1]");
    assert_eq!(local_ty(&t, "a"), "[u8; 3]");
}
