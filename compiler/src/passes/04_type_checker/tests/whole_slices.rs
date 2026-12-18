//! A whole array or growable array is borrowed as a slice only with `&` (D-2026-12-11c, `whole_slices.rs`).

use super::*;

const TOTAL: &str = "u32 total([]u32 xs) { xs.len as u32 }\nu0 zero([]mut u32 xs) { }\n";

#[test]
fn a_whole_list_needs_a_link() {
    let src = format!("{TOTAL}u8 main() {{\n[u32; 4] week = [3, 1, 4, 1]\nn := total(week)\n0\n}}\n");
    err_labeled(&src, "expected a slice `[]u32`, found the array `[u32; 4]`", &["parameter `xs` is declared here"]);
    assert!(fixed(&src, "found the array").contains("n := total(&week)"));
    let src = format!("{TOTAL}u8 main() {{\nv := new [1u32, 2]\n[]u32 s = v\n0\n}}\n");
    assert!(fixed(&src, "found the growable array `[u32]`").contains("[]u32 s = &v"));
}

#[test]
fn a_mutable_slice_needs_a_mutable_link() {
    let src = format!("{TOTAL}u8 main() {{\nmut [u32; 2] a = [1, 2]\nzero(a)\n0\n}}\n");
    assert!(fixed(&src, "expected a slice `[]mut u32`").contains("zero(&mut a)"));
    // an immutable place: the fix is still `&mut`, and a note says the place must be mutable
    let src = format!("{TOTAL}u8 main() {{\n[u32; 2] a = [1, 2]\nzero(a)\n0\n}}\n");
    err(&src, "a mutable slice `[]mut T` needs a place that may be changed");
}

#[test]
fn the_fix_wraps_an_expression_in_parentheses() {
    let src = format!("{TOTAL}u8 main() {{\n[u32; 2] a = [1, 2]\nn := total(a as [u32; 2])\n0\n}}\n");
    assert!(fixed(&src, "found the array").contains("total(&(a as [u32; 2]))"));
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
fn an_implicit_ext_type_of_a_slice_needs_a_link_too() {
    let src = "@implicit ext []char as Name\nu8 main() {\nmut text := new ['a']\nName n = text\n0\n}\n";
    assert!(fixed(src, "expected `Name` (a slice `[]char`)").contains("Name n = &text"));
    let src = "@implicit ext []char as Name\nu8 main() {\nmut text := new ['a']\nn := text as Name\n0\n}\n";
    assert!(fixed(src, "expected `Name`").contains("n := &text as Name"));
    ok("@implicit ext []char as Name\nu8 main() {\nmut text := new ['a']\nName n = &text\nName m = \"lit\"\n0\n}\n");
}

#[test]
fn an_overloaded_call_names_the_overload_a_link_would_select() {
    let src = "u0 put([]u8 b) { }\nu0 put([]char t) { }\nu8 main() {\nv := new [1u8]\nput(v)\n0\n}\n";
    err_labeled(src, "expected a slice `[]u8`, found the growable array `[u8]`", &["the overload `put([]u8 b)`"]);
    assert!(fixed(src, "found the growable array").contains("put(&v)"));
}
