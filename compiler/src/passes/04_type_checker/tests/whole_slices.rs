//! A whole array or growable array converts implicitly to a shared slice; a mutable slice needs `&mut`
//! (D-2026-12-22q, `whole_slices.rs`).

use super::*;

const TOTAL: &str = "u32 total([]u32 xs) { xs.len as u32 }\nu0 zero([]mut u32 xs) { }\n";

#[test]
fn a_whole_list_converts_to_a_shared_slice() {
    let t = ok(&format!(
        "{TOTAL}u8 main() {{\n[u32; 4] week = [3, 1, 4, 1]\nv := new [1u32, 2]\n\
         n := total(week) + total(v) + total(new [5u32])\n[]u32 s = v\n[]u32 r = [1, 2]\n0\n}}\n"
    ));
    assert!(has_coercion(&t, Coercion::ToSlice));
}

#[test]
fn temporaries_and_nested_calls_convert_to_shared_slices() {
    ok("u32 total([]char xs) { xs.len as u32 }\n[char] text() { new ['a', 'b'] }\n\
        u8 main() {\nn := total(text()) + total(f\"x{1}\".to_str())\n0\n}\n");
    ok("u32 total([]u32 xs) { xs.len as u32 }\n[u32] twice([]u32 xs) { mut v := new [u32]\nfor x in xs { v.push(x * 2) }\nv }\n\
        u8 main() {\nv := new [1u32]\nn := total(twice(twice(v)))\n0\n}\n");
}

#[test]
fn returns_and_fields_take_whole_lists_as_shared_slices() {
    ok("struct View([]u32 xs)\n[]u32 all(&[u32] v) { v }\nu8 main() {\nv := new [1u32]\nw := View(v)\n_n := w.xs.len\n0\n}\n");
}

#[test]
fn a_mutable_slice_needs_a_mutable_link() {
    let src = format!("{TOTAL}u8 main() {{\nmut [u32; 2] a = [1, 2]\nzero(a)\n0\n}}\n");
    err_labeled(&src, "expected a mutable slice `[]mut u32`, found the array `[u32; 2]`", &["parameter `xs` is declared here"]);
    assert!(fixed(&src, "expected a mutable slice `[]mut u32`").contains("zero(&mut a)"));
    let src = format!("{TOTAL}u8 main() {{\nmut v := new [1u32, 2]\n[]mut u32 s = v\n0\n}}\n");
    assert!(fixed(&src, "found the growable array `[u32]`").contains("[]mut u32 s = &mut v"));
    // an immutable place: the fix is still `&mut`, and a note says the place must be mutable
    let src = format!("{TOTAL}u8 main() {{\n[u32; 2] a = [1, 2]\nzero(a)\n0\n}}\n");
    err(&src, "a mutable slice `[]mut T` needs a place that may be changed");
}

#[test]
fn the_fix_wraps_an_expression_in_parentheses() {
    let src = format!("{TOTAL}u8 main() {{\nmut [u32; 2] a = [1, 2]\nzero(a as [u32; 2])\n0\n}}\n");
    assert!(fixed(&src, "found the array").contains("zero(&mut (a as [u32; 2]))"));
}

#[test]
fn explicit_links_and_range_indexes_are_slices() {
    let t = ok(&format!(
        "{TOTAL}u8 main() {{\nmut [u32; 4] a = [1, 2, 3, 4]\nv := new [5u32]\n\
         n := total(&a) + total(&v) + total(a[1..]) + total(&[7, 8])\nzero(&mut a)\nzero(a[..2])\n0\n}}\n"
    ));
    assert!(has_coercion(&t, Coercion::ToSlice));
    // a link to the slice is expected: `&a` links to the slice of the elements
    ok_main("[u32; 2] a = [1, 2]\n&[]u32 r = &a");
}

#[test]
fn string_literals_f_strings_and_compiler_views_need_no_link() {
    ok("u0 show([]char s) { }\nu8 main() {\nshow(\"text\")\nshow(f\"n{1}\")\nv := new [1u32, 2]\n\
        _b := v == [1, 2]\n_c := 2 in v\nw := new ['a']\n[char] _d = f\"{w}\"\n0\n}\n");
}

#[test]
fn an_implicit_ext_type_of_a_slice_takes_a_whole_list() {
    ok("@implicit ext []char as Name\nu8 main() {\nmut text := new ['a']\nName n = text\nName m = &text\n\
        Name l = \"lit\"\no := text as Name\n0\n}\n");
    let src = "@implicit ext []mut char as Buf\nu8 main() {\nmut text := new ['a']\nBuf b = text\n0\n}\n";
    assert!(fixed(src, "expected `Buf` (a mutable slice `[]mut char`)").contains("Buf b = &mut text"));
}

#[test]
fn an_overloaded_call_takes_a_whole_list_for_a_shared_slice() {
    ok("u0 put([]u8 b) { }\nu0 put([]char t) { }\nu8 main() {\nv := new [1u8]\nput(v)\nput(&v)\n0\n}\n");
}

#[test]
fn an_overloaded_call_names_the_overload_a_mutable_link_would_select() {
    let src = "u0 put([]mut u8 b) { }\nu0 put([]mut char t) { }\nu8 main() {\nmut v := new [1u8]\nput(v)\n0\n}\n";
    err_labeled(src, "expected a mutable slice `[]mut u8`, found the growable array `[u8]`", &["the overload `put([]mut u8 b)`"]);
    assert!(fixed(src, "found the growable array").contains("put(&mut v)"));
}
