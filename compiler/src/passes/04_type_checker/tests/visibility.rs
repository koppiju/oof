//! The private items of another module (`docs/language-reference/src/items/visibility.md`).

use super::*;

/// The program `main` with a module `lib`, whose items `main` imports by name (`names`).
fn check_with_lib(lib: &str, names: &str, main: &str) -> Diags {
    check_with_module(&format!("use src.lib::{{ {names} }}\n{main}\nu8 main() {{ 0 }}\n"), ("lib", lib))
}

/// The only error of that program.
#[track_caller]
fn only_error(lib: &str, names: &str, main: &str) -> Diag {
    let diags = check_with_lib(lib, names, main);
    let errors: Vec<&Diag> = diags.errors().collect();
    let [error] = errors.as_slice() else { panic!("expected one error, got {errors:#?}") };
    (*error).clone()
}

/// Asserts that the program has no errors.
#[track_caller]
fn accepted(lib: &str, names: &str, main: &str) {
    let diags = check_with_lib(lib, names, main);
    assert!(diags.errors().next().is_none(), "{:#?}", diags.errors().collect::<Vec<_>>());
}

/// The only error of `Self(..)`, written `call`, in an impl of a trait for the type `T` of the module `lib`.
#[track_caller]
fn self_call_error(lib: &str, call: &str) -> Diag {
    let main = format!("trait Forge {{ Self forge() }}\nimpl Forge for T {{ Self forge() {{ {call} }} }}");
    let error = only_error(lib, "T", &main);
    assert_eq!(error.msg, "the field-wise constructor of `T` is private to its module");
    error
}

#[test]
fn self_constructor_of_a_type_with_private_fields() {
    // one error, also if the arguments do not fit the private fields
    let lib = "pub struct T([char] s, i32 n)\nimpl T { pub Self init([char] s) { Self(s, 0) } }";
    for call in ["Self(\"a\", 1)", "Self(\"a\")", "Self(1, 2)"] {
        let error = self_call_error(lib, call);
        assert!(error.notes.iter().any(|n| n.contains("call a public constructor of `T`: `T(..)`")), "{error:#?}");
    }
    // the hint names no constructor where none can be called
    for lib in ["pub struct T(i32 n)", "pub struct T(i32 n)\nimpl T { Self init(u1 b) { Self(1) } }"] {
        let error = self_call_error(lib, "Self(1)");
        assert!(error.notes.iter().any(|n| n.contains("call a public function that returns a `T`")), "{error:#?}");
    }
}

#[test]
fn self_constructor_that_an_init_replaces() {
    let lib = |visibility: &str| format!("pub struct T(pub i32 n)\nimpl T {{ {visibility} Self init(i32 n) {{ Self(n) }} }}");
    let error = self_call_error(&lib("pub"), "Self(1)");
    assert!(error.notes.iter().any(|n| n.contains("call the constructor `init` instead: `T(..)`")), "{error:#?}");
    assert!(error.labels.iter().any(|l| l.msg.contains("replaces the field-wise one")), "{error:#?}");
    // `T(..)` would be an error too
    let error = self_call_error(&lib(""), "Self(1)");
    assert!(error.notes.iter().any(|n| n.contains("declare the constructor `init` `pub`")), "{error:#?}");
    // `T(..)` needs a bound that the impl does not have
    let lib = "pub struct T[A: Copy](pub A n)\nimpl T[A: Copy + Ord] { pub Self init(A n) { Self(n) } }";
    let blanket = |bounds: &str, name: &str| {
        format!("trait Same {{ Self .same() }}\nimpl Same for T[B: {bounds}] {{ Self .same() {{ {name}(this.n) }} }}")
    };
    let error = only_error(lib, "T", &blanket("Copy", "Self"));
    assert!(error.notes.iter().any(|n| n.contains("the constructor `init` needs `B: Ord`")), "{error:#?}");
    accepted(lib, "T", &blanket("Copy + Ord", "T"));
}

/// A type whose field-wise constructor is replaced for one instance only.
const REPLACED_FOR_I32: &str =
    "@copy pub struct T[A: Copy](pub A n)\nimpl T[i32] { pub Self init(i32 n) { if n < 0 { return Self(0) }\n Self(n) } }";

#[test]
fn constructors_replaced_for_some_instances_are_not_called_by_generic_code() {
    // for `T[i32]`, both would go around `init`
    let depends = "which constructor `T(..)` calls depends on the type arguments of `T[B]`";
    let error = only_error(REPLACED_FOR_I32, "T", "T[B] make[B: Copy](B n) { T[B](n) }");
    assert_eq!(error.msg, depends);
    assert!(error.labels.iter().any(|l| l.msg.contains("replaces the field-wise one for `T[i32]`")), "{error:#?}");
    // without type arguments too
    for call in ["T(n)", "T(n: n)"] {
        let error = only_error(REPLACED_FOR_I32, "T", &format!("T[B] make[B: Copy](B n) {{ {call} }}"));
        assert_eq!(error.msg, depends);
    }
    let blanket = "trait Same { Self .same() }\nimpl Same for T[B: Copy] { Self .same() { Self(this.n) } }";
    let error = only_error(REPLACED_FOR_I32, "T", blanket);
    assert_eq!(error.msg, "the field-wise constructor of `T` is private to its module");
    assert!(error.notes.iter().any(|n| n.contains("take the `T` as a parameter")), "{error:#?}");
    // the module of the type as well: only `Self(..)` in its impls goes around `init`
    err(&format!("{REPLACED_FOR_I32}\nT[B] make[B: Copy](B n) {{ T[B](n) }}\nu8 main() {{ 0 }}"), depends);
    ok(&format!("{REPLACED_FOR_I32}\nimpl T[B: Copy] {{ Self of(B n) {{ Self(n) }} }}\nu8 main() {{ 0 }}"));
}

#[test]
fn instances_without_a_replacing_init_keep_the_field_wise_constructor() {
    let known = "trait Forge { Self .forge() }\nimpl Forge for T[u8] { Self .forge() { Self(1) } }\nT[u8] make() { T[u8](1) }";
    accepted(REPLACED_FOR_I32, "T", known);
    // `P[[B]]` is never a `P[i32]`
    let lib = "pub struct P[A](pub A n)\nimpl P[i32] { pub Self init(i32 n) { Self(n) } }";
    accepted(lib, "P", "P[[B]] list[B: Affine]([B] xs) { P[[B]](xs) }");
    // an `init` of other types replaces nothing
    let lib = "@copy pub struct T[A: Copy](pub A n)\nimpl T[i32] { pub Self init(u1 b) { Self(1) } }";
    accepted(lib, "T", "T[B] make[B: Copy](B n) { T[B](n) }");
}

#[test]
fn private_functions_are_not_values_in_other_modules() {
    let lib = "@copy pub struct Cents(i64 value)\nimpl Cents { pub Self zero() { Self(0) }\n Self raw(i64 v) { Self(v) } }";
    accepted(lib, "Cents", "Cents make() { f := Cents::zero; f() }");
    let foreign = "trait Forge { Self .forge() }\nimpl Forge for Cents { Self .forge() { f := Self::raw; f(-1) } }";
    for code in ["Cents make() { f := Cents::raw; f(-1) }", foreign] {
        let error = only_error(lib, "Cents", code);
        assert!(error.msg.contains("raw` is private"), "{error:#?}");
    }
    ok(&format!("{lib}\nCents make() {{ f := Cents::raw; f(-1) }}\nu8 main() {{ 0 }}"));
}

#[test]
fn private_constants_are_not_read_in_other_modules() {
    let lib = "pub struct T(usize at)\nimpl T { pub usize SEEN = 2\n usize HID = 9\n pub usize NEXT = Self::HID + 1 }";
    accepted(lib, "T", "u8 first([u8; T::SEEN] a) { a[0] }\nusize G = T::NEXT\nusize g() { T::SEEN + G }");
    for code in [
        "usize g() { T::HID }",
        "usize G = T::HID + 1",
        "u8 first([u8; T::HID] a) { a[0] }",
        "u0 g() { [u8; T::HID] a = [0; 9]\n discard a }",
        "trait Mk { usize mk() }\nimpl Mk for T { usize mk() { Self::HID } }",
        "u8 g(usize n) { match n { T::HID => 1, _ => 2 } }",
        "u8 g(usize n) { match n { 0 | 3..=T::HID => 1, _ => 2 } }",
        "u8 g(?usize n) { if some(T::HID) = n { 1 } else { 2 } }",
    ] {
        let diags = check_with_lib(lib, "T", code);
        let error = diags.errors().next().unwrap_or_else(|| panic!("{code}: no error"));
        assert!(error.msg.ends_with("::HID` is private"), "{code}: {error:#?}");
    }
    // nor matched: a pattern names a variant, whatever the constant is
    let diags = check_with_lib(lib, "T", "u8 g(usize n) { match n { T::HID => 1, _ => 0 } }");
    assert!(diags.errors().next().is_some_and(|d| d.msg.contains("T::HID")), "{diags:#?}");
    ok(&format!("{lib}\nusize g() {{ T::HID }}\nu8 main() {{ 0 }}"));
}

/// Conditions call only the functions that code at the same place could call.
#[test]
fn private_functions_are_not_called_in_conditions_of_other_modules() {
    let lib = "pub struct T(usize at)\nimpl T {\n    @pure pub u1 .shown() { this.at > 0 }\n    @pure u1 .hidden() { this.at > 1 }\n    \
               @pure pub u1 fine(usize n) { n > 0 }\n    @pure u1 secret(usize n) { n > 1 }\n}";
    accepted(lib, "T", "u0 f(&T t: t.shown()) { }\nu0 g(usize n: T::fine(n)) { }");
    for code in ["u0 f(&T t: t.hidden()) { }", "u0 g(usize n: T::secret(n)) { }"] {
        let diags = check_with_lib(lib, "T", code);
        assert!(diags.errors().next().is_some_and(|d| d.msg.ends_with("is private")), "{code}: {diags:#?}");
    }
}

/// Nor do they read anything that code at the same place could not read.
#[test]
fn private_fields_and_constants_are_not_read_in_conditions_of_other_modules() {
    let lib = "pub struct T(pub usize at, usize hid, pub In part)\npub struct In(u8 deep)\nimpl T { pub usize SEEN = 2\n usize HID = 9 }";
    accepted(lib, "T", "u0 f(&T t: t.at < T::SEEN) { }");
    for (code, private) in [
        ("u0 f(&T t: t.hid == 0) { }", "field `hid` of `T`"),
        ("u0 f(&T t: t.part.deep == 0) { }", "field `deep` of `In`"),
        ("u0 f(usize n: n < T::HID) { }", "constant `T::HID`"),
        ("struct S(usize n: n < T::HID)", "constant `T::HID`"),
        ("u0 f() { usize n: n < T::HID = 1\n discard n }", "constant `T::HID`"),
        ("u0 f(&T t) { ensure t.hid == 0 }", "field `hid` of `T`"),
    ] {
        let diags = check_with_lib(lib, "T", code);
        assert!(diags.errors().next().is_some_and(|d| d.msg == format!("{private} is private")), "{code}: {diags:#?}");
    }
    ok(&format!("{lib}\nu0 f(&T t: t.hid < T::HID && t.part.deep == 0) {{ }}\nu8 main() {{ 0 }}"));
}
