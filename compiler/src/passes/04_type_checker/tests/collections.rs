//! List literals for implicit constructors and generic types declared without type arguments
//! (`expr/collections.rs`).

use super::*;

/// A minimal collection with an implicit constructor taking a growable array, independent of liboof.
const BAG: &str = "struct Bag[T]([T] items)\nimpl Bag[T] {\n    @implicit pub Self init([T] items) { Self(items) }\n}\n";

/// The type arguments of the local `name` of `main`, a generic struct.
fn local_args(t: &Typed, name: &str) -> Vec<String> {
    let l = main_body(t).locals.iter().find(|l| l.name == name).unwrap_or_else(|| panic!("no local {name}"));
    match t.types.kind(l.ty) {
        TyKind::Struct { args, .. } => args.iter().map(|a| ty_name(t, *a)).collect(),
        k => panic!("`{name}` is no struct: {k:?}"),
    }
}

#[test]
fn literals_initialize_collections_where_one_is_expected() {
    let src = format!("{BAG}usize n(Bag[u8] b) {{ b.items.len }}\nu8 main() {{ Bag[u8] b = [1, 2]\nk := n([3]); 0 }}");
    let t = ok(&src);
    assert!(has_coercion(&t, Coercion::ImplicitInit));
    assert_eq!(local_args(&t, "b"), ["u8"]);
}

#[test]
fn omitted_type_arguments_come_from_the_initializer() {
    let t = ok(&format!(
        "{BAG}Bag[u1] flags() {{ [true] }}\nu8 main() {{ Bag a = [1, 2]\nBag t = [\"x\", \"yz\"]\nBag f = flags()\n0 }}"
    ));
    assert_eq!(local_args(&t, "a"), ["i32"]);
    assert_eq!(local_args(&t, "t"), ["[char]"]);
    assert_eq!(local_args(&t, "f"), ["u1"]);
}

#[test]
fn omitted_type_arguments_must_be_inferable() {
    err(&format!("{BAG}u8 main() {{ Bag b = []\n0 }}"), "cannot infer the type arguments of `Bag`");
    err(&format!("{BAG}u8 main() {{ Bag b = 5\n0 }}"), "`Bag` without type arguments cannot take them from a");
    // only all type arguments may be omitted, and only in a local variable declaration with an initializer
    err("struct P[A, B](A a, B b)\nu8 main() { P[u8] p = P(1, 2)\n0 }", "`P` takes 2 type arguments but 1 given");
    err(&format!("{BAG}usize n(Bag b) {{ 0 }}\nu8 main() {{ 0 }}"), "`Bag` takes 1 type argument but 0 given");
    err(&format!("{BAG}u8 main() {{ Bag b\n0 }}"), "`Bag` takes 1 type argument but 0 given");
}
