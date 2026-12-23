//! Indexing of user types through `Index` and `IndexMut` (D-2026-12-21h).

use super::*;

/// A grid with both indexing traits, a read-only list with `Index` alone, and a board with two `Index` impls.
const TYPES: &str = "struct Grid([u32] cells)\n\
    impl Index[usize, u32] for Grid { &u32 .index(usize i) { &this.cells[i] } }\n\
    impl IndexMut[usize, u32] for Grid { &mut u32 mut.index_mut(usize i) { &mut this.cells[i] } }\n\
    struct Frozen([u32] cells)\n\
    impl Index[usize, u32] for Frozen { &u32 .index(usize i) { &this.cells[i] } }\n\
    struct Board([u32] cells)\n\
    impl Index[usize, u32] for Board { &u32 .index(usize i) { &this.cells[i] } }\n\
    impl Index[(usize, usize), u32] for Board { &u32 .index((usize, usize) at) { &this.cells[at.0 * 2 + at.1] } }\n";

#[test]
fn an_index_reads_the_element_through_index() {
    let t = ok(&format!(
        "{TYPES}u8 main() {{ g := Grid([1, 2])\n x := g[1]\n r := &g[0]\n f := Frozen([3])\n y := f[0]\n 0 }}"
    ));
    assert_eq!(local_ty(&t, "x"), "u32");
    assert_eq!(local_ty(&t, "r"), "&u32");
    assert_eq!(local_ty(&t, "y"), "u32");
}

#[test]
fn changes_go_through_index_mut() {
    let t = ok(&format!(
        "{TYPES}u8 main() {{ mut g := Grid([1, 2])\n g[0] = 3\n g[1] += 1\n r := &mut g[0]\n *r = 4\n 0 }}"
    ));
    assert_eq!(local_ty(&t, "r"), "&mut u32");
}

#[test]
fn the_key_type_selects_among_several_impls() {
    let t = ok(&format!(
        "{TYPES}u8 main() {{ b := Board([1, 2, 3])\n x := b[2usize]\n s := &b[(0usize, 1usize)]\n 0 }}"
    ));
    assert_eq!(local_ty(&t, "x"), "u32");
    assert_eq!(local_ty(&t, "s"), "&u32");
    err(
        &format!("{TYPES}u8 main() {{ b := Board([1])\n discard b[1u8]\n 0 }}"),
        "`Board` cannot be indexed with a key of type `u8`",
    );
}

#[test]
fn an_ambiguous_key_is_one_error_naming_the_key_types() {
    let src = "struct B([u32] cells)\n\
        impl Index[u8, u32] for B { &u32 .index(u8 i) { &this.cells[0] } }\n\
        impl Index[usize, u32] for B { &u32 .index(usize i) { &this.cells[1] } }\n\
        impl IndexMut[usize, u32] for B { &mut u32 mut.index_mut(usize i) { &mut this.cells[1] } }\n\
        u8 main() { mut b := B([1, 2])\n b[1] = 7\n 0 }";
    let (_, diags) = check(src);
    let errors: Vec<&String> = diags.errors().map(|d| &d.msg).collect();
    assert_eq!(errors.len(), 1, "{errors:#?}");
    assert!(errors[0].contains("it may be one of `u8`, `usize`"), "{errors:#?}");
}

#[test]
fn a_lock_of_an_element_goes_through_index_mut() {
    ok(&format!("{TYPES}u8 main() {{ mut g := Grid([1])\n lock g[0] as mut v {{ v += 1 }}\n 0 }}"));
    err(
        &format!("{TYPES}u8 main() {{ mut f := Frozen([1])\n lock f[0] as mut v {{ v += 1 }}\n 0 }}"),
        "implements `Index[usize, u32]` but not `IndexMut[usize, u32]`",
    );
}

#[test]
fn a_change_without_index_mut_names_the_index_impl() {
    for change in ["f[0] = 1", "f[0] += 1", "r := &mut f[0]"] {
        err_labeled(
            &format!("{TYPES}u8 main() {{ mut f := Frozen([3])\n {change}\n 0 }}"),
            "implements `Index[usize, u32]` but not `IndexMut[usize, u32]`",
            &["`Frozen` implements `Index[usize, u32]` here", "needs `IndexMut[usize, u32]`"],
        );
    }
}

#[test]
fn a_change_needs_a_mutable_container() {
    err(&format!("{TYPES}u8 main() {{ g := Grid([1])\n g[0] = 2\n 0 }}"), "`g` is not declared `mut`");
    err(
        &format!("{TYPES}u0 set(&Grid g) {{ g[0] = 2 }}\nu8 main() {{ 0 }}"),
        "it is reached through the immutable link `&Grid`",
    );
    ok(&format!("{TYPES}u0 set(&mut Grid g) {{ g[0] = 2 }}\nu8 main() {{ 0 }}"));
}

#[test]
fn nested_indexes_change_every_container_on_the_path() {
    let src = "struct Rows([[u32]] rows)\n\
        impl Index[usize, [u32]] for Rows { &[u32] .index(usize i) { &this.rows[i] } }\n\
        impl IndexMut[usize, [u32]] for Rows { &mut [u32] mut.index_mut(usize i) { &mut this.rows[i] } }\n";
    ok(&format!("{src}u8 main() {{ mut r := Rows([[1, 2]])\n r[0][1] = 5\n r[0].push(3)\n 0 }}"));
    err(&format!("{src}u8 main() {{ r := Rows([[1, 2]])\n r[0][1] = 5\n 0 }}"), "`r` is not declared `mut`");
}

#[test]
fn index_mut_requires_the_index_impl_with_the_same_arguments() {
    let tally = "struct Tally([u32] n)\n\
        impl IndexMut[usize, u32] for Tally { &mut u32 mut.index_mut(usize i) { &mut this.n[i] } }\n";
    err_labeled(
        &format!("{tally}u8 main() {{ 0 }}"),
        "`Tally` implements `IndexMut` but not its supertrait `Index[usize, u32]`",
        &["`IndexMut` requires `Index[usize, u32]` here"],
    );
    let other_key = format!("{tally}impl Index[u32, u32] for Tally {{ &u32 .index(u32 i) {{ &this.n[0] }} }}\nu8 main() {{ 0 }}");
    err(&other_key, "not its supertrait `Index[usize, u32]`");
}

#[test]
fn a_type_without_index_cannot_be_indexed() {
    err_labeled(
        "struct Plain(u32 x)\nu8 main() { p := Plain(1)\n discard p[0]\n 0 }",
        "values of types that implement `Index[K, V]`",
        &["this has type `Plain`"],
    );
}

#[test]
fn types_with_supertrait_impls_are_indexed_as_before() {
    let src = "trait Sized2 { usize .size() }\n\
        trait Table: Sized2 { u32 .first() { 0 } }\n\
        struct T([u32] cells)\n\
        impl Sized2 for T { usize .size() { this.cells.len } }\n\
        impl Table for T {}\n\
        impl Index[usize, u32] for T { &u32 .index(usize i) { &this.cells[i] } }\n\
        impl IndexMut[usize, u32] for T { &mut u32 mut.index_mut(usize i) { &mut this.cells[i] } }\n\
        u32 total[X: Table](&X x) { x.first() +% x.size() as u32 }\n";
    let t = ok(&format!("{src}u8 main() {{ mut t := T([1, 2])\n t[1] += 1\n x := t[1]\n discard total(&t)\n 0 }}"));
    assert_eq!(local_ty(&t, "x"), "u32");
}
