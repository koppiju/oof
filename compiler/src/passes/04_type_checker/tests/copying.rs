//! Which structs and enums are copy types (`docs/language-reference/src/ownership/copy-move.md`, "Copy"): with an attribute
//! as declared, without one if every member is copied and there is no destructor.

use super::*;
use crate::datastructures::types::copying::{Copying, WhyMoved};

/// Declarations that the members of the cases use.
const TYPES: &str = "struct Num(u32 v)\nstruct Text([char] t)\n@affine struct Ticket(u32 id)\n@linear struct Lease(u32 id)\n\
                     struct Fd(i32 fd)\nimpl Fd { @implicit pub u0 drop(Self self) { } }\nstruct Box[T](T v)\n\
                     @copy struct Cursor(&mut u32 at)\n@copy struct Pair[T: Copy](T a, T b)\n\
                     @copy struct View[T](#T at)\next Num as Id\next Text as Name\nenum Color(Red, Green)\next #u8 as Address\n";

/// Whether the type `X`, declared by `decl` next to [`TYPES`], is copied.
fn copying(decl: &str) -> Copying {
    let t = ok(&format!("{TYPES}{decl}\nu8 main() {{ 0 }}"));
    let of_struct = t.structs.values().find(|s| s.fields.iter().any(|f| f.name == "x")).map(|s| s.copying.clone());
    let of_enum = || t.enums.values().find(|e| e.variants.iter().any(|v| v.name == "X1")).map(|e| e.copying.clone());
    of_struct.or_else(of_enum).expect("a struct with a field `x` or an enum with a variant `X1`")
}

fn moved_by(members: &[usize]) -> Copying {
    Copying::Never(WhyMoved::Members(members.to_vec()))
}

#[test]
fn types_of_copied_members_are_copied() {
    for ty in [
        "u32", "?char", "[u8; 4]", "(u1, f32)", "Num", "Color", "Box[Num]", "?Box[[u8; 2]]", "&Text", "?&X", "[]char",
        "fn u0 (u8)", "Id", "Result[u32, Color]", "Result[u0, Color]", "Cursor", "Box[&Text]",
        "Pair[u32]", "Pair[&Text]", "View[u32]", "(u32 id, Num num)",
    ] {
        assert_eq!(copying(&format!("struct X({ty} x)")), Copying::ALWAYS, "{ty}");
        assert_eq!(copying(&format!("enum X(X1({ty}), X2)")), Copying::ALWAYS, "{ty}");
    }
    assert_eq!(copying("enum X(X1, X2)"), Copying::ALWAYS);
}

#[test]
fn a_member_that_is_moved_makes_its_type_move() {
    for ty in [
        "*u32", "[u8]", "?*X", "Text", "Ticket", "Fd", "(u8, Ticket)", "[Ticket; 2]", "Box[Text]", "Box[Ticket]", "Name",
        "Result[u32, Text]", "(u32 id, Text text)", "(Ticket first, u8 second)",
    ] {
        assert_eq!(copying(&format!("struct X(u8 a, {ty} x)")), moved_by(&[1]), "{ty}");
        assert_eq!(copying(&format!("enum X(X0(u8), X1({ty}, u8))")), moved_by(&[1]), "{ty}");
    }
}

/// `&mut T`, `[]mut T` and raw pointers are copy types, but a struct around them is only copied if it says so.
#[test]
fn handles_are_not_copied_silently() {
    for ty in [
        "&mut u32", "?&mut X", "[]mut u8", "#u8", "#mut u8", "(u8, &mut u32)", "[?#mut u8; 2]", "Box[&mut u32]", "Box[#u8]",
        "Box[(u8, #mut u8)]", "Address", "Pair[#mut u8]", "?Pair[&mut u32]", "(u8, Pair[[]mut u8])", "Pair[Pair[#u8]]",
        "Box[Pair[#u8]]", "Pair[Address]",
    ] {
        assert_eq!(copying(&format!("struct X({ty} x)")), moved_by(&[0]), "{ty}");
        // a type argument is no way around the rule, also for a struct that is declared `@copy`
        if !ty.starts_with("Box") {
            assert_eq!(copying(&format!("@copy struct X({ty} x)")), Copying::Declared(vec![]), "{ty}");
        }
    }
    err(&format!("{TYPES}@copy struct X(Box[#u8] x)\nu8 main() {{ 0 }}"), "`Box[#u8]`, which is not a copy type");
}

#[test]
fn attributes_and_destructors_decide_first() {
    assert_eq!(copying("@affine struct X(u32 x)"), Copying::Never(WhyMoved::Affine));
    assert_eq!(copying("@affine enum X(X1, X2)"), Copying::Never(WhyMoved::Affine));
    assert_eq!(copying("@linear struct X(u32 x)"), Copying::Never(WhyMoved::Linear));
    let with_destructor = "struct X(u32 x)\nimpl X { @implicit pub u0 drop(Self self) { } }";
    assert_eq!(copying(with_destructor), Copying::Never(WhyMoved::Destructor));
}

/// A type declared as the type of a field follows the same rule, and decides over the struct around it.
#[test]
fn types_declared_inside_a_struct_are_copied_if_they_can_be() {
    let of_kind = |src: &str| {
        let t = ok(&format!("{TYPES}{src}\nu8 main() {{ 0 }}"));
        let kind = t.enums.values().find(|e| e.variants.iter().any(|v| v.name == "K1")).expect("the nested enum").copying.clone();
        let outer = t.structs.values().find(|s| s.fields.iter().any(|f| f.name == "kind")).expect("the struct").copying.clone();
        (kind, outer)
    };
    assert_eq!(of_kind("struct X(enum Kind(K1(u8), K2) kind, usize at)"), (Copying::ALWAYS, Copying::ALWAYS));
    assert_eq!(of_kind("struct X(enum Kind(K1(Text), K2) kind, usize at)"), (moved_by(&[0]), moved_by(&[0])));
    let affine = Copying::Never(WhyMoved::Affine);
    assert_eq!(of_kind("struct X(\n@affine\nenum Kind(K1(u8), K2) kind, usize at)"), (affine.clone(), moved_by(&[0])));
    assert_eq!(of_kind("@affine\nstruct X(enum Kind(K1(u8), K2) kind, usize at)"), (Copying::ALWAYS, affine));
    let declared = Copying::Declared(vec![]);
    assert_eq!(of_kind("struct X(\n@copy\nenum Kind(K1(u8), K2) kind, usize at)"), (declared, Copying::ALWAYS));
}

/// A generic type is copied for the type arguments that make its members copy types.
#[test]
fn generic_types_are_copied_per_instance() {
    let copied = |decl: &str, value: &str| {
        let t = ok(&format!("{TYPES}{decl}\nu8 main() {{ a := {value}; _b := a; 0 }}"));
        let body = &t.bodies[&t.main.expect("a `main`")];
        t.is_copy(body.locals.iter().find(|l| l.name == "a").expect("the local").ty)
    };
    for decl in ["struct X[T](T x)", "enum X[T](X(T), Y)", "@linear(T) struct X[T](T x)"] {
        let decl = decl.replace("X(T)", "X1(T)");
        let value = |v: &str| if decl.starts_with("enum") { format!("X::X1({v})") } else { format!("X({v})") };
        for v in ["1u8", "Num(1)", "Box(true)", "Color::Red"] {
            assert!(copied(&decl, &value(v)), "{decl} of {v}");
        }
        for v in ["new 1", "Ticket(1)", "Box(Ticket(1))", "Fd(1)"] {
            assert!(!copied(&decl, &value(v)), "{decl} of {v}");
        }
    }
    let link = "struct X[T](&T x)\nX[T] to[T](&T t) { X(t) }";
    assert!(copied(link, "to(&Ticket(1))"), "a link is copied, whatever it leads to");
    // the type arguments follow the same rule as the members
    let handles = "struct X[T](T x)\nX[T] of[T](T t) { X(t) }\nu8 LOW = 1";
    for v in ["&LOW as #u8", "(1u8, &LOW as #u8)", "some(&LOW as #u8)", "&LOW as #u8 as Address"] {
        assert!(!copied(handles, &format!("of({v})")), "X of {v}");
    }
    assert!(copied(handles, "of(&LOW)"));
    assert!(!copied("struct X[T](T x)\n@tls mut u8 HIGH = 1", "X(&mut HIGH)"));
}

#[test]
fn a_clone_impl_needs_a_type_that_is_moved() {
    let id = "struct H(u32 id)\nimpl Clone for H { Self .clone() { H(this.id + 1) } }\nu8 main() { 0 }";
    err_labeled(
        id,
        "`H` is a copy type and cannot implement `Clone` explicitly [copy types are cloned by copying; hint: remove the impl, or \
         declare the type `@affine` if its values must not be copied without calling `clone`]",
        &["copied, since all its fields can be copied and it has no destructor"],
    );
    ok(&format!("@affine {id}"));
}

#[test]
fn unmet_copy_bounds_say_why() {
    let bound = |use_: &str| format!("{TYPES}u0 f[T: Copy](T t) {{}}\nstruct W(&mut u32 x)\nu8 main() {{ {use_}\n0 }}");
    err(&bound("f(Ticket(1))"), "`Ticket` is declared `@affine`, so its values are never copied");
    err(&bound("f(Fd(1))"), "`Fd` has a destructor, so its values cannot be copied");
    err(&bound("mut u32 n = 1\nf(W(&mut n))"), "none of which may give write access or be a raw pointer unless the type is declared `@copy`");
    // the field that is the reason
    err_labeled(
        "struct Cfg(u32 n, [char] s)\nu0 f[T: Copy](T t) {}\nu8 main() { f(Cfg(1, \"a\"))\n0 }",
        "the trait bound `Cfg: Copy` is not satisfied",
        &["`Cfg` is only moved because of field `s`: `[char]` is not a copy type"],
    );
}

/// Every error about a value that is moved names what makes its type move, also through the types of fields.
#[test]
fn errors_about_moved_parts_name_the_field() {
    let types = "struct Name([char] s)\nstruct Tok(u32 at, Name name)\nstruct Lexer(?Tok last, [Tok] all)\n";
    let labels = [
        "`Tok` is only moved because of field `name`: `Name` is not a copy type",
        "`Name` is moved because field `s` is: `[char]` is not a copy type",
    ];
    let pattern = "impl Lexer { ?Tok .last() { if some(t) = this.last { return some(t) }\nnone } }\nu8 main() { 0 }";
    err_labeled(&format!("{types}{pattern}"), "cannot move the value of the move type `Tok` out of this place", &labels);
    let elements = "u0 f([]Tok all) { for t in all { _t := t } }\nu8 main() { 0 }";
    err_labeled(&format!("{types}{elements}"), "cannot move the elements of type `Tok`", &labels);
    err_labeled(&format!("{types}@copy struct K(Tok t)\nu8 main() {{ 0 }}"), "which is not a copy type", &labels);
}
