//! Enums (`docs/book/src/items/enums.md`): C-like enums and sum types — declarations, copy-ness, construction,
//! variant patterns and the exhaustiveness of `match` over them.

use super::*;

const SHAPE: &str = "enum Shape { Circle(f64), Rect(f64 w, f64 h), Empty }\n";
const ITEM: &str = "class Res(i32 id)\nenum Item { Single(Res), Boxed(*Res), Nothing }\n";

/// Whether the enum named `name` is a copy type.
fn enum_is_copy(t: &Typed, name: &str) -> bool {
    let e = t.enums.values().find(|e| e.variants.iter().any(|v| v.name == name)).expect("enum");
    e.is_copy
}

#[test]
fn sum_type_declarations() {
    let t = ok(&format!("{SHAPE}{ITEM}enum List {{ Cons(u32, ?*List), Nil }}\nu8 main() {{ 0 }}"));
    let rect = t.enums.values().flat_map(|e| &e.variants).find(|v| v.name == "Rect").expect("Rect");
    assert_eq!(rect.field_names, ["w", "h"]);
    assert!(enum_is_copy(&t, "Circle"), "all payloads are copy types");
    assert!(!enum_is_copy(&t, "Single") && !enum_is_copy(&t, "Cons"), "payloads of move types");
    let t = ok("enum Log { Line(i32) }\nimpl Log { u0 drop(Self self) {} }\nu8 main() { 0 }");
    assert!(!enum_is_copy(&t, "Line"), "an enum with a destructor is a move type");

    err("enum E { A(i32), B = 2 }\nu8 main() { 0 }", "discriminants are only allowed on C-like enums");
    err("enum E { A(pub i32 x) }\nu8 main() { 0 }", "cannot be `pub`");
    err("enum E { A(i32 x, i32 x) }\nu8 main() { 0 }", "duplicate field name `x`");
    err("enum E { A(u0) }\nu8 main() { 0 }", "a payload cannot have type `u0`");
    err("enum Bad { A(Bad), B }\nu8 main() { 0 }", "`Bad` contains itself");
    err("struct S(E e)\nenum E { A(S), B }\nu8 main() { 0 }", "contains itself");
    err(&format!("{SHAPE}struct C(Item i)\n{ITEM}u8 main() {{ 0 }}"), "is not a copy type");
}
