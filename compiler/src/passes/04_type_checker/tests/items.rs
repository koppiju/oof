//! Structs and features that are not supported yet (enums: `enums.rs`).

use super::*;

// ------------------------------------------------------------------------------------------------
// structs, fields, constructors
// ------------------------------------------------------------------------------------------------

#[test]
fn struct_rules() {
    err("struct Bad(u32 v, ?Bad next)\nu8 main() { 0 }", "`Bad` contains itself");
    ok("class Node(u32 v, ?*Node next)\nu8 main() { 0 }");
    err("struct S(u0 x)\nu8 main() { 0 }", "a field cannot have type `u0`");
    err("struct Holder(*u32 p)\nu8 main() { 0 }", "which is not a copy type");
}

/// `@copy` and `@clone` were replaced by `struct`/`class` and `@impl(Clone)`; `@impl` is for structs and classes.
#[test]
fn removed_and_misplaced_type_attributes() {
    err("@copy\nstruct S(i32 v)\nu8 main() { 0 }", "the attribute `@copy` does not exist [a `struct` is always a copy type");
    err("@clone\nclass C(*i32 v)\nu8 main() { 0 }", "the attribute `@clone` does not exist [write `@impl(Clone)`");
    err("@copy\nenum E { A }\nu8 main() { 0 }", "the attribute `@copy` does not exist");
    err("@impl(Clone)\nenum E { A }\nu8 main() { 0 }", "`@impl` is only allowed on structs and classes");
    err("@impl(Clone)\nu8 main() { 0 }", "`@impl` is only allowed on structs and classes");
}

// ------------------------------------------------------------------------------------------------
// unsupported features
// ------------------------------------------------------------------------------------------------

#[test]
fn unsupported_features_are_reported() {
    err_main("f := fn u32 { 11 }", "lambdas are not supported yet");
}
