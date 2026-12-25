//! `ext` types: new nominal types with the representation of another type (D150).

use super::*;

#[test]
fn an_ext_type_is_distinct_from_its_representation() {
    ok("ext u64 as Meters\nu8 main() { Meters d = 100; 0 }");
    err("ext u64 as Meters\nu8 main() { Meters d = 100; u64 x = d; 0 }", "mismatched types: expected `u64`, found `Meters`");
    err(
        "ext u64 as Meters\next u64 as Seconds\nu8 main() { Meters d = 1; Seconds t = 2; v := d / t; 0 }",
        "mismatched operand types for `/`: `Meters` and `Seconds`",
    );
}

#[test]
fn primitive_representations_keep_their_operators_and_literals() {
    ok("ext u64 as Meters
        ext f64 as Ratio
        ext u1 as Flag
        u8 main() {
            Meters d = 100
            Meters e = d + d * 2
            u1 c = e > d
            Ratio r = -1.5
            Flag f = true as Flag
            Flag g = !f
            0
        }");
    err("ext u8 as Small\nu8 main() { Small s = 300; 0 }", "integer literal `300` does not fit in `Small`");
}

#[test]
fn conversions_follow_the_attribute() {
    ok("@implicit ext u64 as Meters\nu8 main() { Meters d = 5; u64 x = d; Meters y = x; 0 }");
    ok("@explicit ext u64 as Meters\nu8 main() { Meters d = 5; u64 x = d as u64; Meters y = x as Meters; 0 }");
    err("@explicit ext u64 as Meters\nu8 main() { Meters d = 5; u64 x = d; 0 }", "its values convert only with `as`");
    err("@explicit @implicit ext u64 as Meters\nu8 main() { 0 }", "`@explicit` and `@implicit` exclude each other");
    // the declaring module always converts with `as`
    ok("ext [u8] as Bytes\nu8 main() { Bytes b = new [1, 2] as Bytes; [u8] raw = b as [u8]; 0 }");
    let src = "@explicit ext u64 as Meters\nu8 main() { Meters d = 5; u64 x = d; 0 }";
    assert_eq!(fixed(src, "mismatched types"), src.replace("u64 x = d;", "u64 x = d as u64;"));
}

#[test]
fn ext_types_get_impls_and_inherit_those_of_their_representation() {
    ok("ext u64 as Meters
        impl Meters {
            Self km(u64 n) { (n * 1000) as Meters }
            u1 .long() { *this > 1000 }
        }
        u1 longer[T: Ord](T a, T b) { a > b }
        u8 main() { Meters m = Meters::km(2); u1 l = m.long(); u1 c = longer(m, 5); 0 }");
    ok("@copy struct Point(i32 x, i32 y)
        impl Point { i32 .sum() { this.x + this.y } }
        ext Point as Pixel
        impl Pixel { i32 .twice() { this.sum() * 2 } }
        u8 main() { Pixel p = Pixel(1, 2); i32 s = p.sum() + p.twice() + p.x; 0 }");
}

#[test]
fn generic_ext_types_take_concrete_impls() {
    ok("ext [T] as Stack[T]
        impl Stack[T] { usize .depth() { this.len } }
        impl Stack[u32] { u32 .top() { this[this.len - 1] } }
        u8 main() { Stack[u32] s = new [1u32] as Stack[u32]; u32 t = s.top(); usize d = s.depth(); 0 }");
    err(
        "ext [T] as Stack[T]\nimpl Stack[u32] { u32 .top() { 0 } }\nu8 main() { Stack[u8] s = new [1u8] as Stack[u8]; s.top(); 0 }",
        "`top` is not defined for `Stack[u8]`",
    );
}

#[test]
fn variants_and_patterns_through_an_ext_type() {
    ok("@copy enum Color(Red, Green)
        ext Color as Hue
        u8 main() {
            Hue h = Hue::Green
            match h { Red => {}, Green => {} }
            0
        }");
}

#[test]
fn owner_mutability_is_part_of_the_representation() {
    ok("struct Node(i32 v)\next *mut Node as Handle\nu8 main() { Handle n = new Node(1) as Handle; n.v = 2; 0 }");
    err(
        "struct Node(i32 v)\next *Node as Frozen\nu8 main() { Frozen n = new Node(1) as Frozen; n.v = 2; 0 }",
        "read-only owner",
    );
}

#[test]
fn an_ext_type_cannot_contain_itself() {
    err("ext ?*Rope as Rope\nu8 main() { 0 }", "the representation of `Rope` contains `Rope` itself");
    err("ext [B] as A\next ?A as B\nu8 main() { 0 }", "contains");
}

#[test]
fn ext_names_follow_the_item_rules() {
    err("ext u64 as Meters\nu8 main() { Meters := 3; 0 }", "`Meters` is already the name of an extension type");
    err("ext u64 as u32\nu8 main() { 0 }", "`u32` is a primitive type and cannot name an `ext` type");
    err("ext [T] as List[u8]\nu8 main() { 0 }", "`u8` is a primitive type and cannot name a generic parameter");
}

/// A method call is looked up on the receiver's own type: text does not find the methods of an `@implicit` ext type
/// of text. The error says how to convert first, and its fix converts with `as`.
#[test]
fn methods_of_text_ext_types_need_a_conversion() {
    let src = "@implicit ext []char as Name\nimpl Name {\n pub usize .size() { this.len }\n}\n\
               u8 main() {\n n := \"ab\".size()\n 0\n}\n";
    let d = error_with(src, "no method `size`");
    let hint = "`size` is a method of `Name`; convert first: `Name n = \"ab\"` or `(\"ab\" as Name).size()`";
    assert_eq!(d.hints()[0], hint);
    let converted = fixed(src, "no method `size`");
    assert!(converted.contains("n := (\"ab\" as Name).size()"), "{converted}");
    ok(&converted);
}
