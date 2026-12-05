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

/// A minimal map-like collection whose implicit constructor takes pairs.
const PAIRS: &str = "struct Pairs[K, V]([(K, V)] items)\nimpl Pairs[K, V] {\n    \
                     @implicit pub Self init([(K, V)] items) { Self(items) }\n}\n";

#[test]
fn omitted_type_arguments_come_from_the_elements_of_a_for() {
    let t = ok(&format!(
        "{BAG}{PAIRS}[u32] data() {{ [1, 2] }}\nu8 main() {{\n\
         Pairs p = for i in 0..10usize {{ (i, f\"{{i}}\") }}\n\
         Bag s = for x in data() {{ x * 2 }}\n\
         Bag f = for x in data() {{ if x > 1 {{ x }} }}\n\
         Bag g = for x in data() {{ f\"<{{x}}>\" }}\n\
         Bag h = for x in data() {{ \"x\" }}\n\
         Bag d = for i in 0..10 {{ i }}\n0 }}"
    ));
    assert_eq!(local_args(&t, "p"), ["usize", "[char]"], "f-strings become text");
    assert_eq!(local_args(&t, "s"), ["u32"]);
    assert_eq!(local_args(&t, "f"), ["u32"], "a filtering body gives its payload type");
    assert_eq!(local_args(&t, "g"), ["[char]"]);
    assert_eq!(local_args(&t, "h"), ["[char]"], "a text literal is owned text");
    assert_eq!(local_args(&t, "d"), ["i32"], "an untyped number defaults to `i32`");
}

#[test]
fn the_elements_of_a_for_must_determine_the_type_arguments() {
    let pairs = |body: &str| format!("{BAG}{PAIRS}u8 main() {{\n{body}\n0 }}");
    err_labeled(
        &pairs("Pairs p = for i in 0..3usize { i }"),
        "cannot infer the type arguments of `Pairs`",
        &["its elements have type `usize`", "the `@implicit` constructor taking a `[(K, V)]`"],
    );
    err(&pairs("Pairs p = for i in 0..3usize { i }"), "the elements of a `Pairs` have the form `(K, V)`");
    let unit = format!("{BAG}u0 note(i32 i) {{ }}\nu8 main() {{ Bag b = for i in 0..3 {{ note(i) }}\n0 }}");
    err_labeled(&unit, "cannot infer the type arguments of `Bag`", &["this loop collects no values"]);
    // a text literal inside an element stays a link to it, which a collection cannot own; with the type arguments
    // given it becomes owned text
    err(&pairs("Pairs p = for i in 0..3usize { (i, \"x\") }"), "these hold links to text literals");
    let t = ok(&pairs("Pairs[usize, [char]] p = for i in 0..3usize { (i, \"x\") }"));
    assert_eq!(local_args(&t, "p"), ["usize", "[char]"]);
}
