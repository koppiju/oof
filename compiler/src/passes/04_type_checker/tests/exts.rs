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

/// `G` implements `Show` itself, for the type arguments that implement `B1`; `Q`, its representation, does for all.
const OWN_IMPL: &str = "trait Show { u0 .show() }
trait B1 { u0 .b1() {} }
impl B1 for u8 {}
struct Q[T: Affine](T q)
impl Show for Q[T: Affine] { u0 .show() {} }
impl Fmt for Q[T: Affine] { u0 .fmt(&mut Formatter out) { out.write(\"Q\") } }
ext Q[T] as G[T: Affine]
impl Show for G[T: B1 + Affine] { u0 .show() {} }
impl Fmt for G[T: B1 + Affine] { u0 .fmt(&mut Formatter out) { out.write(\"G\") } }
";

/// An impl of its own replaces that of the representation, also where a bound of it is not satisfied: no use falls back.
#[test]
fn uses_of_an_ext_type_never_fall_back_to_an_impl_it_replaces() {
    let program = |body: &str| format!("{OWN_IMPL}u0 s[T: Show + Affine](T a) {{ a.show() }}\nu8 main() {{ {body}\n 0 }}");
    ok(&program("G(1u8).show()\n s(G(1u8))\n [char] t = f\"{G(1u8)} {[G(1u8)]}\""));
    for (body, bound) in [
        ("G(1i32).show()", "`G[i32]: Show`"),
        ("(&G(1i32)).show()", "`G[i32]: Show`"),
        ("s(G(1i32))", "`G[i32]: Show`"),
    ] {
        let d = error_with(&program(body), &format!("the trait bound {bound} is not satisfied"));
        let notes = d.notes.join("\n");
        assert!(notes.contains("requires `T: B1`, and `T` is `i32` here"), "{body}: {notes}");
        assert_eq!(d.hints(), ["implement `B1` for `i32`, or use a type argument that implements it"], "{body}");
        assert!(d.labels.iter().any(|l| l.msg.contains("this is the impl of `Show` for `G[T]`")), "{body}: {:?}", d.labels);
    }
    for body in ["[char] t = f\"{G(1i32)}\"", "[char] t = f\"{[G(1i32)]}\"", "[char] t = f\"{some(G(1i32))}\""] {
        let d = error_with(&program(body), "cannot be formatted");
        assert_eq!(d.hints(), ["implement `B1` for `i32`, or use a type argument that implements it"], "{body}");
    }
}

/// The bound that is not satisfied is the reason also where the value is a part of what is formatted, compared or
/// cloned: an element, a payload, a member of a tuple, a field.
#[test]
fn an_unmet_impl_is_the_reason_for_the_types_that_contain_the_ext_type() {
    let hint = "implement `B1` for `i32`, or use a type argument that implements it";
    let only_if = |ty: &str| format!("`{ty}` implements `Fmt` only if `G[i32]` does");
    let fields = "@impl(Fmt) struct Box[T: Affine](T x)\n";
    for (ty, value) in [
        ("[G[i32]; 1]", "[G(1i32)]"),
        ("[G[i32]]", "new [G(1i32)]"),
        ("[[G[i32]; 1]; 1]", "[[G(1i32)]]"),
        ("?[G[i32]; 1]", "some([G(1i32)])"),
        ("[?G[i32]; 1]", "[some(G(1i32))]"),
        ("(u8, G[i32])", "(1u8, G(1i32))"),
    ] {
        let d = error_with(&format!("{OWN_IMPL}u8 main() {{ {ty} v = {value}\n [char] t = f\"{{v}}\"\n 0 }}"), "cannot be formatted");
        assert_eq!(d.hints(), [hint], "{ty}");
        assert!(d.notes.contains(&only_if(ty)), "{ty}: {:?}", d.notes);
    }
    for value in ["Box(G(1i32))", "Box([G(1i32)])", "[Box(some(G(1i32)))]", "Box(Box((1u8, G(1i32))))"] {
        let d = error_with(&format!("{OWN_IMPL}{fields}u8 main() {{ v := {value}\n [char] t = f\"{{v}}\"\n 0 }}"), "cannot be formatted");
        assert_eq!(d.hints(), [hint], "{value}");
    }
    for field in ["G[i32]", "[G[i32]]", "?G[i32]", "(u8, G[i32])"] {
        let d = error_with(&format!("{OWN_IMPL}@impl(Fmt) struct W({field} x)\nu8 main() {{ 0 }}"), "`@impl(Fmt)` is not possible for `W`");
        assert_eq!(d.hints(), [hint], "{field}");
    }
}

/// Types that contain each other, and an impl whose bound leads back to the type itself: the reason is found, once.
#[test]
fn the_reason_of_an_unmet_impl_is_found_in_recursive_types() {
    let show = |decl: &str| format!("{decl}struct S(u8 v)\nu0 show[T: Fmt + Affine](&T x) {{}}\nu0 f(&A[u8] a) {{ show(a) }}\nu8 main() {{ 0 }}");
    let d = error_with(&show("@impl(Fmt) struct A[T](?*B[T] b, S s)\n@impl(Fmt) struct B[T](?*A[T] a)\n"), "`A[u8]: Fmt`");
    assert_eq!(d.hints(), ["implement `Fmt` for `S`"]);
    let wrapped = "struct W[T: Affine](?*T x)\nimpl Fmt for W[T: Fmt + Affine] { u0 .fmt(&mut Formatter out) {} }\n\
                   @impl(Fmt) struct A[T](W[B[T]] b, S s)\n@impl(Fmt) struct B[T](W[A[T]] a)\n";
    let d = error_with(&show(wrapped), "`A[u8]: Fmt`");
    assert_eq!(d.hints().len(), 1, "{:?}", d.hints());
}

/// A generic body does not take the impl of the representation where that of the `ext` type depends on a type parameter.
#[test]
fn a_generic_body_needs_the_bound_of_the_impl_it_uses() {
    let program = |bounds: &str, body: &str| format!("{OWN_IMPL}u0 gg[T: {bounds}](T a) {{ {body} }}\nu8 main() {{ gg(1u8)\n 0 }}");
    for body in ["G(a).show()", "[char] t = f\"{G(a)}\""] {
        let d = error_with(&program("Affine", body), "G[T]");
        assert_eq!(d.hints(), ["add the bound to the type parameter: `T: B1`"], "{body}");
        ok(&program("Affine + B1", body));
    }
    // an impl for one instance: the body can be used for it
    let decl = "trait Show { u0 .show() }\nstruct Q[T: Affine](T q)\nimpl Show for Q[T: Affine] { u0 .show() {} }\n\
                ext Q[T] as G[T: Affine]\nimpl Show for G[u8] { u0 .show() {} }\n";
    let d = error_with(&format!("{decl}u0 gg[T: Affine](T a) {{ G(a).show() }}\nu8 main() {{ gg(1u8)\n 0 }}"), "`G[T]: Show`");
    assert!(d.labels.iter().any(|l| l.msg.contains("`G[u8]`")), "{:?}", d.labels);
    ok(&format!("{decl}u8 main() {{ G(1u16).show()\n 0 }}"));
}

/// Indexing, `in` and `for` use what the `ext` type implements itself.
#[test]
fn indexing_and_loops_use_the_impls_of_the_ext_type() {
    let decl = "struct Q[T: Copy](T q)\nimpl Index[usize, T] for Q[T: Copy] { &T .index(usize k) { &this.q } }\n\
                trait B1 {}\nimpl B1 for u8 {}\next Q[T] as G[T: Copy]\next Q[T] as P[T: Copy]\n\
                impl Index[usize, T] for G[T: Copy + B1] { &T .index(usize k) { &this.q } }\n";
    let program = |body: &str| format!("{decl}u8 main() {{ {body}\n 0 }}");
    ok(&program("g := G(1u8)\n x := g[0]"));
    ok(&program("p := P(1i32)\n x := p[0]"));
    let d = error_with(&program("g := G(1i32)\n x := g[0]"), "`G[i32]`");
    assert_eq!(d.hints(), ["implement `B1` for `i32`, or use a type argument that implements it"]);
}
