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
